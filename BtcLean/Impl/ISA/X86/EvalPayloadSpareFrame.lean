import BtcLean.Impl.ISA.X86.EvalPayloadSpareFill

/-!
  # Readback after an in-place x86-64 push

  The previous headers and all other live bytes remain available outside
  the return word, frame spill, selected element and stack end field.
  The reader buffer is distinct from the newly allocated payload.

  Checked claims:
  * The entire previous header range and the reader contents are retained.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Payload

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)

set_option maxRecDepth 65536

variable {live : Word → Prop} {p : Permissions} {m heap out : Memory}
  {bias sp buf ptr array elt stack a : Word} {bytes : List UInt8} {d count cap n k : Nat}
  {s : State}

/-- The earlier live reads outside the four written ranges survive the push. -/
def SpareEffects (live : Word → Prop) (sp stack elt : Word) (m out : Memory) : Prop :=
  ∀ a k, Span live a k → DisjointRead (sp - 8) 8 a k →
    DisjointRead (sp + 112#64) 8 a k → DisjointRead (stack + 8) 8 a k →
    DisjointRead elt 24 a k → readLE out a k = readLE m a k

/-- Publication adds only the spill and stack end to the earlier write footprint. -/
theorem SpareKept.published (keep : SpareKept live sp elt m heap) (stack ptr : Word) (n : Nat) :
    SpareEffects live sp stack elt m (sparePublished heap sp stack elt ptr n) := by
  intro a k span link scratch header item
  unfold sparePublished
  rw [(Output.narrow scratch (by decide : 4 ≤ 8)).read_store, header.read_store,
    scratch.read_store, (item.storeField 8 8 (by decide)).read_store, keep _ _ span link item]

/-- The caller's frame preserves every read outside the eight-byte scratch slot. -/
theorem SpareEffects.frame (keep : SpareEffects (spareLive live array count) sp stack
    (spareSlot array d) m out)
    (env : SpareInputs p live m bias sp stack array buf d count cap bytes)
    (i k : Nat) (fits : i + k ≤ 1848)
    (safe : DisjointRead (sp + 112#64) 8 (sp + word i) k) :
    readLE out (sp + word i) k = readLE m (sp + word i) k :=
  keep _ _ ((env.frame.2.2.field i k fits).mono (fun _ h => .inl h))
    ((spareLink sp).field i k fits) safe
    ((env.object.2.2.2.1.flip.storeField 8 8 (by decide)).field i k fits)
    ((env.slot.2 env.frame.2.2).field i k fits)

/-- Every earlier header byte is retained, even when the append consumes
the last vacant slot. -/
theorem SpareEffects.prior (keep : SpareEffects (spareLive live array count) sp stack
    (spareSlot array d) m out)
    (env : SpareInputs p live m bias sp stack array buf d count cap bytes)
    (i k : Nat) (fits : i + k ≤ 24 * d) :
    readLE out (array + word i) k = readLE m (array + word i) k := by
  have lt := env.room
  have size := env.storage.2.2.2.1
  have legal : i + k ≤ 24 * count := by omega
  have previous : DisjointRead (spareSlot array d) 24 array (24 * d) := by
    apply DisjointRead.flip
    intro j hj
    rw [spareSlot, BitVec.add_assoc, BitVec.add_comm array, BitVec.add_sub_cancel,
      BitVec.toNat_add, word, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  exact keep _ _ ((bufferLive env.storage).field i k legal)
    ((env.storage.apart env.link.2.2.1).flip.field i k legal)
    (((env.storage.apart env.frame.2.2).flip.storeField 112 8 (by decide)).field i k legal)
    (((env.storage.apart env.object.2.2.1).flip.storeField 8 8 (by decide)).field i k legal)
    (previous.field i k fits)

/-- The current reader retains its original header, bytes and capacity. -/
theorem SpareEffects.reader (keep : SpareEffects (spareLive live array count) sp stack
    (spareSlot array d) m out)
    (env : SpareInputs p live m bias sp stack array buf d count cap bytes) :
    Output.Holds out (sp + 288#64) buf (buf + word cap) bytes := by
  have safe : DisjointRead (sp + 112#64) 8 (sp + 288#64) 24 :=
    DisjointRead.atOffsets sp (by decide)
  have sep : DisjointRead (sp - 8) 8 (sp + 288#64) 24 :=
    (spareLink sp).field 288 24 (by decide)
  refine ⟨env.reader.1.after ?_, ?_⟩
  · intro i hi
    exact keep _ _ (((env.frame.2.2.field 288 24 (by decide)).field i 8 hi).mono
      (fun _ h => .inl h)) (sep.field i 8 hi) (safe.field i 8 hi)
      (((env.object.2.2.2.1.flip.storeField 8 8 (by decide)).field 288 24 (by decide)).field i 8 hi)
      (((env.slot.2 env.frame.2.2).field 288 24 (by decide)).field i 8 hi)
  · obtain ⟨_, span, frame, stack, link⟩ := env.source
    intro i hi
    have fits : i + 1 ≤ cap := by have := env.size.2.2; omega
    have eq := keep _ _ ((span.field i 1 fits).mono (fun _ h => .inl h))
      (link.field i 1 fits) ((frame.storeField 112 8 (by decide)).field i 1 fits)
      ((stack.storeField 8 8 (by decide)).field i 1 fits) ((env.slot.2 span).field i 1 fits)
    rw [Btcd.RiscV.readByte, Btcd.RiscV.readByte] at eq
    apply Eq.trans _ (env.reader.2 i hi)
    simpa [BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq

end BtcLean.Impl.ISA.X86.Eval.Payload
