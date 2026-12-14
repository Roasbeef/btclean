import BtcLean.Impl.ISA.RV64.StackCopyGrowCopy

/-!
  # Reassembling the RV64 stack after the payload copy

  The caller must be able to recover the old elements from the
  new array even if the allocator reuses the old storage after release. The
  relocation copies each earlier triple of pointers into the fresh
  array and finalizes the new element.

  Checked claims:
  * Relocation preserves the caller saves, new bytes and all live
    reads outside the helper frame.
  * Every old header appears at the same index in the new allocation.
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

/-- At the release branch, both the newly appended element and
the previous vector headers are available in the fresh array. -/
def Rearranged (live : Word → Prop) (base sp guard canary old dest ptr : Word)
    (count : Nat) (r : Nat → Word) (m : Memory) (bytes : List UInt8) (t : State) : Prop :=
  let slot := dest + word (24 * count)
  t.pc = base + 230 ∧
  Moving sp guard old (old + word (24 * count)) (word (2 * count))
    dest (old + word (24 * count)) slot r t.regs ∧
  Saved t.mem sp canary r ∧ Heap.Preserved live sp 112 m t.mem ∧
  Output.Holds t.mem slot ptr (ptr + word bytes.length) bytes ∧
  ∀ j, j < count → ∀ a b c,
    Output.Header m (old + word (24 * j)) a b c →
    Output.Header t.mem (dest + word (24 * j)) a b c

/-- With the payload copied, the linked loop moves every previous
header and commits the new payload while preserving the caller's
protected reads outside the frame. -/
theorem moveLarger
    (env : GrowthInputs p live m r base sp guard canary old count)
    (array : Heap.Fresh (beforeMove live old count) p.readable p.writable 0 0 dest (48 * count))
    (storage : Heap.Fresh (bothArrays live old dest count) p.readable p.writable 0 0 ptr
      bytes.length)
    (saved : Saved s.mem sp canary r)
    (done : CopiedGrowth live base sp guard old dest ptr count r m bytes s) :
    CheckedArrives p s (Rearranged live base sp guard canary old dest ptr count r m bytes) := by
  obtain ⟨pc, state, header, payload, kept⟩ := done
  obtain ⟨addr, next, mem⟩ := s
  dsimp only at pc state header payload kept saved
  subst addr
  have prior : Heap.Preserved live sp 112 m mem :=
    fun _ _ h away => kept _ _ (beforeMove_prior h) away
  have fits : 24 * (count + 1) ≤ 48 * count := by have := env.depth.1; omega
  have write : Span p.writable dest (24 * (count + 1)) := by
    simpa using array.2.1.field 0 _ (show 0 + 24 * (count + 1) ≤ _ by omega)
  have earlier := bufferLive env.array
  have gap : DisjointRead dest (24 * (count + 1)) old (24 * count) :=
    fun j hj => fits.trans (array.apart earlier j hj)
  have align : old.toNat % 8 = 0 := by have := env.array.2.2.1; omega
  have fa : dest.toNat % 8 = 0 := by have := array.2.2.1; omega
  obtain ⟨w, trace, loc, held, writes, inserted, movedAll⟩ :=
    moveExisting (env.code.after prior).mapped env.exec env.array.1.2.1 align write fa gap
      env.depth.1 env.depth.2 rfl header state
  have same (a : Word) (k : Nat) (span : Span live a k) :
      readLE w.mem a k = readLE mem a k :=
    writes a k (fun j hj => fits.trans (array.apart (beforeMove_prior span) j hj))
  refine ⟨w, trace, loc, held, ?_, (fun a k span safe =>
    (same _ _ span).trans (prior a k span safe)), ⟨inserted, ?_⟩, ?_⟩
  · have wordAt (off : Word) (hi : off.toNat + 8 ≤ 112) :
        readLE w.mem (sp + off) 8 = readLE mem (sp + off) 8 :=
      same _ _ (by simpa using env.frame.1.field off.toNat 8 hi)
    simp (disch := decide) only [Saved, wordAt]
    exact saved
  · have untouched := (storage.apart (bufferLive array)).flip
    have disjoint : DisjointRead dest (24 * (count + 1)) ptr bytes.length :=
      fun j hj => fits.trans (untouched j hj)
    exact fun i hi => (writes.byte disjoint hi).trans (payload i hi)
  · intro j hj a b c entry
    have slot := earlier.field (24 * j) 24 (by omega)
    have safe := (env.array.apart env.frame.1).flip.field (24 * j) 24 (by omega)
    exact movedAll j hj a b c (entry.after fun i hi =>
      kept _ _ (slot.field i 8 hi) (safe.field i 8 hi))

end BtcLean.Impl.ISA.RV64.StackCopy
