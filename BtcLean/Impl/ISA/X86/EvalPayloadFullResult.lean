import BtcLean.Impl.ISA.X86.EvalPayloadFullInsert

/-!
  # The x86-64 helper returns the relocated stack to EvalScript

  The interpreter receives a different allocation whose elements are
  in their previous order. Reads in the old array are needed only in
  the input state, because sized delete may overwrite that storage.

  Checked claims:
  * The last item holds the source bytes and the previous headers move in order.
  * The interpreter frame, reader and other disjoint live regions survive.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Payload

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)

open StackCopy (DataAllocation beforeMove bothArrays afterMove)
open Numeric (pushLink pushLink_read)

set_option maxRecDepth 65536

variable {live : Word → Prop} {p : Permissions} {m heap out : Memory} {f : Flags}
  {r regs : Nat → Word} {base bias fn sp low fs canary stack old array ptr buf a : Word}
  {op : UInt8} {tail rest bytes : List UInt8} {token : Script.Token} {n d cap k : Nat}
  {s t u : State} {response : State → Option State}

variable {script : Word}

/-- The helper and its caller preserve live reads outside the stack object
and the 120 bytes containing the nested frame and incoming link. -/
def FullEffects (live : Word → Prop) (low stack : Word) (m out : Memory) : Prop :=
  ∀ a n, Span live a n → DisjointRead (low + 16) 120 a n → DisjointRead stack 24 a n →
    readLE out a n = readLE m a n

/-- Every retained byte has its old value. -/
theorem FullEffects.byte {i : Nat} (keep : FullEffects live low stack m out)
    (span : Span live a k) (frame : DisjointRead (low + 16) 120 a k)
    (away : DisjointRead stack 24 a k) (hi : i < k) :
    out (a + word i) = m (a + word i) := by
  have same := keep _ _ (span.field i 1 (by omega)) (frame.field i 1 (by omega))
    (away.field i 1 (by omega))
  rw [Btcd.RiscV.readByte, Btcd.RiscV.readByte] at same
  simpa [BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) same

/-- The helper's writes and replies preserve every live executable image. -/
theorem FullEffects.mapped {code : Array (BitVec 8)}
    (keep : FullEffects live low stack m out)
    (env : FullInputs p live m bias sp low fs canary stack old buf d cap bytes)
    (image : Mapped a code m) (exec : UserSpan p.executable a code.size)
    (text : Span live a code.size) : Mapped a code out :=
  fun i hi => (keep.byte text (textAway env.caller.write exec)
    (textAway env.caller.output.2.2.1 exec) hi).trans (image i hi)

/-- At the depth test the caller has the doubled array, the new payload,
the reader and a relocation guarantee for every preceding element. -/
structure FullStack (live : Word → Prop) (sp low stack old array buf ptr : Word)
    (d cap : Nat) (m out : Memory) (bytes : List UInt8) : Prop where
  /-- The stack has grown by one and capacity has doubled. -/
  head : Output.Header out stack array (spareSlot array (d + 1)) (spareSlot array (2 * d))
  /-- The new top holds the entire current payload. -/
  item : Output.Holds out (spareSlot array d) ptr (ptr + word bytes.length) bytes
  /-- Each old header appears at the same index of the new array. -/
  earlier : ∀ i, i < d → ∀ a b c, Output.Header m (spareSlot old i) a b c →
    Output.Header out (spareSlot array i) a b c
  /-- The temporary vector retains its original size and capacity. -/
  reader : Output.Holds out (sp + 288#64) buf (buf + word cap) bytes
  /-- The entire interpreter frame is preserved. -/
  frame : ∀ i k, i + k ≤ 1856 → readLE out (sp + word i) k = readLE m (sp + word i) k
  /-- Other live reads outside the main stack and helper frame retain their input values. -/
  effects : FullEffects live low stack m out

/-- The interpreter sees the original post-read cursor at the depth test. -/
theorem FullStack.position (result : FullStack live sp low stack old array buf ptr d cap
    m out token.data)
    (cursor : readLE m (sp + 184#64) 8 = a + word token.byteSize) :
    readLE out (sp + 184#64) 8 = a + word token.byteSize :=
  (result.frame 184 8 (by decide)).trans cursor

/-- The helper postcondition relative to its pushed link implies the
full relocation, frame and reader postcondition at the caller. -/
theorem FullInputs.result
    (env : FullInputs p live m bias sp low fs canary stack old buf d cap bytes)
    (call : AppendCall (bias + coreAMD64EvalScriptBase) sp low fs stack script
      (spareSlot old d) m t)
    (post : StackCopy.Appended live t.regs (low + 16) fs old array ptr d t.mem bytes u) :
    FullStack live sp low stack old array buf ptr d cap m u.mem bytes := by
  obtain ⟨_, _, _, _, _, dst, _, _, _, state⟩ := call
  obtain ⟨_, _, _, head, item, moved, keep⟩ := post
  rw [dst] at head keep
  have effects : FullEffects live low stack m u.mem := by
    intro a n span safe away
    have link := safe.storeField 112 8 (by decide)
    rw [BitVec.add_assoc] at link
    rw [keep _ _ span (Output.narrow safe (by decide)) away, state]
    exact link.read_store _ _
  have frame (i k : Nat) (fits : i + k ≤ 1856) :=
    effects _ _ (env.frame.2.2.1.field i k fits)
      (((above env.caller.depth).storeField 16 120 (by decide)).field i k fits)
      (env.frame.2.2.2.field i k fits)
  refine ⟨?_, item, ?_, ⟨env.reader.1.after ?_, ?_⟩, frame, effects⟩
  · unfold spareSlot
    rw [← Nat.mul_assoc]
    exact head
  · intro i hi a b c before
    apply moved i hi a b c
    rw [state]
    exact before.after fun j hj =>
      ((env.oldLink.field (24 * i) 24 (by omega)).field j 8 hj).read_store _ _
  · intro i hi
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact frame (288 + i) 8 (by omega)
  · intro i hi
    exact (effects.byte env.source.2.1 (env.source.2.2.1.storeField 16 120 (by decide))
      env.source.2.2.2 (hi.trans_le env.size.2.2)).trans (env.reader.2 i hi)

end BtcLean.Impl.ISA.X86.Eval.Payload
