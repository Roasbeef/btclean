import BtcLean.Impl.ISA.RV64.StackCopyGrow

/-!
  # Allocating the payload of a push onto a full RV64 stack

  The helper inserts the new vector after the previous elements.
  The previous array stays live until the relocation loop finishes.
  The first allocation is reserved in full during the second call.

  Checked claims:
  * The two requests ask for twice the old array size and the
    exact nonempty payload length, in that order.
  * The saved frame, old elements and protected reads survive both
    allocations and the stores that clear the new slot.
-/

namespace BtcLean.Impl.ISA.RV64.StackCopy

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Eval.Payload (withBuffer bufferLive freshPrior)
open Eval.Numeric (ViaNew)

set_option maxRecDepth 8192

variable {p : Permissions} {live : Word → Prop} {response : State → Option State}
  {base sp guard canary old dest buf ptr : Word} {count n cap : Nat}
  {m heap : Memory} {r regs : Nat → Word} {s t : State} {bytes : List UInt8}

/-- The old allocation remains protected until relocation ends. -/
abbrev beforeMove (live : Word → Prop) (old : Word) (count : Nat) :=
  withBuffer live old (24 * count)

/-- The larger allocation must also survive the payload request. -/
abbrev bothArrays (live : Word → Prop) (old dest : Word) (count : Nat) :=
  withBuffer (beforeMove live old count) dest (48 * count)

/-- The live reads from the original caller include the saved
state and source header outside the helper frame. -/
theorem beforeMove_prior {a : Word} {k : Nat} (span : Span live a k) :
    Span (beforeMove live old count) a k :=
  span.mono (fun _ h => .inl h)

/-- The new header is aligned and writable inside the doubled array. -/
theorem growthSlot (array : Heap.Fresh live p.readable p.writable 0 0 dest (48 * count))
    (pos : 0 < count) :
    Span p.writable (dest + word (24 * count)) 24 ∧
    (dest + word (24 * count)).toNat % 8 = 0 := by
  refine ⟨array.2.1.field _ _ (by omega), ?_⟩
  have align := array.2.2.1
  have bound := array.2.2.2.1
  rw [BitVec.toNat_add, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 24 * count < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : dest.toNat + 24 * count < 2 ^ 64)]
  omega

/-- Reached calls must preserve the two arrays and supply fresh
storage for the requested byte count. -/
def GrowDataRuntime (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (base sp old : Word) (count n : Nat) (entry : State) : Prop :=
  ∀ dest first call,
    ViaNew p (beforeMove live old count) response (base + 0x25ae10) (base + 446)
      sp (word (48 * count)) dest entry first →
    Heap.Fresh (beforeMove live old count) p.readable p.writable 0 0 dest (48 * count) →
    CheckedTrace p first call → call.pc = base + 0x25ae10 →
    Text.Mapped call.pc coreRV64OperatorNew call.mem →
    TextAccess p call.pc coreRV64OperatorNew.size → call.regs 2 = sp →
    sp.toNat % 16 = 0 → call.regs 1 = base + 152 → call.regs 10 = word n →
    0 < n → n ≤ 520 →
    ∃ back, response call = some back ∧ GetOp.Resumes (bothArrays live old dest count) call back ∧
      Heap.Fresh (bothArrays live old dest count) p.readable p.writable 0 0 (back.regs 10) n

/-- Two linked allocation requests and responses identify the
new array and payload pointers. -/
def ViaGrowth (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (base sp old dest ptr : Word) (count n : Nat) (s t : State) : Prop :=
  ∃ first, ViaNew p (beforeMove live old count) response (base + 0x25ae10) (base + 446)
      sp (word (48 * count)) dest s first ∧
    ViaNew p (bothArrays live old dest count) response (base + 0x25ae10) (base + 152)
      sp (word n) ptr first t

/-- A preserved source vector still has the same length, contents
and capacity even after a shorter second reader result. -/
theorem GrowthInputs.sourceAfter (env : GrowthInputs p live m r base sp guard canary old count)
    (payload : Output.Holds m (r 12) buf (buf + word cap) bytes)
    (src : Span live buf bytes.length) (gap : DisjointRead sp 112 buf bytes.length)
    (kept : Heap.Preserved (beforeMove live old count) sp 112 m heap) :
    Output.Holds heap (r 12) buf (buf + word cap) bytes := by
  have area := env.source.1
  refine ⟨payload.1.after (fun i hi => kept _ _ (beforeMove_prior (area.field i 8 hi))
    (env.source.2.2.2.1.field i 8 hi)), ?_⟩
  exact fun i hi => (kept.byte (beforeMove_prior src) gap hi).trans (payload.2 i hi)

/-- The second request and the three stores that precede it
preserve the prior array and the source, and record the slot after
the final old element. -/
theorem allocateLarger (env : GrowthInputs p live m r base sp guard canary old count)
    (payload : Output.Holds m (r 12) buf (buf + word cap) bytes)
    (src : Span live buf bytes.length) (gap : DisjointRead sp 112 buf bytes.length)
    (pos : 0 < bytes.length) (bound : bytes.length ≤ 520)
    (header : GrowRuntime p (beforeMove live old count) response base sp count ⟨base, r, m⟩)
    (data : GrowDataRuntime p live response base sp old count bytes.length ⟨base, r, m⟩) :
    ∃ dest regs heap, ViaGrowth p live response base sp old dest (regs 10) count bytes.length
        ⟨base, r, m⟩ ⟨base + 152, regs, heap⟩ ∧
      Heap.Fresh (beforeMove live old count) p.readable p.writable 0 0 dest (48 * count) ∧
      Heap.Fresh (bothArrays live old dest count) p.readable p.writable 0 0 (regs 10) bytes.length ∧
      AcquiredAt sp guard old (old + word (24 * count)) (word (2 * count)) dest
        (dest + word (24 * count)) bytes.length r regs ∧
      Saved heap sp canary r ∧ Heap.Preserved (beforeMove live old count) sp 112 m heap := by
  obtain ⟨rs, mem, first, array, saved, kept, held⟩ := reserveArray env header
  have source := env.sourceAfter payload src gap kept
  obtain ⟨write, aligned⟩ := growthSlot array env.depth.1
  have prior : Heap.Preserved live sp 112 m mem :=
    fun _ _ h gap => kept _ _ (beforeMove_prior h) gap
  obtain ⟨call, trace, target, link, size, across, same⟩ :=
    requestDataAt (env.code.after prior).mapped env.source.2.1 env.source.2.2.1 write aligned
      source.1.2.1 source.1.1 pos bound held rfl (BitVec.add_comm _ _) env.exec
  have image : Text.Mapped call.pc coreRV64OperatorNew call.mem := by
    rw [target]
    exact trace.mapped (env.alloc.after prior).mapped env.entry.2
  have exec : TextAccess p call.pc coreRV64OperatorNew.size := target.symm ▸ env.entry
  obtain ⟨⟨pc, next, out⟩, reply, resume, fresh⟩ :=
    data _ _ _ first array trace target image exec across.1.1 env.caller.2.2 link size pos bound
  have back := resume.1.trans link
  dsimp only at back
  subst pc
  have still (a : Word) (k : Nat) (span : Span (beforeMove live old count) a k) :
      readLE out a k = readLE mem a k := by
    have slot := (array.apart span).storeField (24 * count) 24 (by have := env.depth.1; omega)
    exact (resume.2.2.read (span.mono (fun _ h => .inl h))).trans
      (same.symm ▸ clearHeader_frame _ _ _ _ slot)
  refine ⟨rs 10, next, out, ⟨_, first, ⟨call, _, trace, target, image, exec, across.1.1,
    link, size, reply, resume, rfl, .refl⟩⟩, array, fresh, ?_, ?_, ?_⟩
  · have abi := resume.2.1
    dsimp only at abi
    simp (disch := decide) only [AcquiredAt, Kept, abi]
    exact across
  · have wordAt (off : Word) (hi : off.toNat + 8 ≤ 112) :
        readLE out (sp + off) 8 = readLE mem (sp + off) 8 :=
      still _ _ (beforeMove_prior (by simpa using env.frame.1.field off.toNat 8 hi))
    simp (disch := decide) only [Saved, wordAt]
    exact saved
  · exact fun a k span safe => (still _ _ span).trans (kept _ _ span safe)

end BtcLean.Impl.ISA.RV64.StackCopy
