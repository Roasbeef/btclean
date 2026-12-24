import BtcLean.Impl.ISA.X86.CheckSigCopyInline
import BtcLean.Impl.ISA.X86.HeapCall

/-!
  # The storage request of x86-64 EvalChecksig

  A script code of more than 28 bytes needs a heap block. The helper
  spills the two ends of the range and the length, and calls malloc.

  Checked claims:
  * The call asks for exactly the length of the script code.
  * The spilled values are in place at the call.
-/

namespace BtcLean.Impl.ISA.X86.CheckSig

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {sp fs data : Word} {n : Nat}

/-- The values that the helper needs after the call. -/
structure Spilled (heap : Memory) (sp data : Word) (n : Nat) (kind : Word) : Prop where
  /-- The length. -/
  length : readLE heap (sp + 8#64) 8 = word n
  /-- The first address. -/
  first : readLE heap (sp + 16#64) 8 = data
  /-- The end address. -/
  last : readLE heap (sp + 24#64) 8 = data + word n
  /-- The signature version. -/
  kind : readLE heap (sp + 44#64) 4 = kind

/-- The helper reaches malloc with the length as its argument. -/
theorem copyRequest (code : Linked p m) (room : Room p sp) (top : r 4 = sp)
    (first : r 2 = data) (last : r 1 = data + word n) (large : 28 < n) (small : n < 2 ^ 31) :
    CheckedArrives p ⟨here + 352, r, f, m, fs⟩ (fun t => ∃ heap,
      Calling sp fs r heap (HeapService.malloc).base (here + 420) t ∧ t.regs 7 = word n ∧
      Changes (spots sp [(8, 72)]) m heap ∧
      Spilled heap sp data n (((r 3).truncate 32).zeroExtend 64)) := by
  have ex := (code .helper).2
  replace code := (code .helper).1
  simp only [Code.base, Code.image] at code ex
  have low := Counts.low (n := n) (by omega)
  have value := Counts.value (n := n) (by omega)
  have direct := Counts.inline (n := n) (by omega)
  x86_walk code ex room [top, first, last, Counts.distance, low, value, direct,
    Nat.not_le.mpr large, Counts.low28, decide_false, ↓reduceIte, Bool.false_eq_true]
  refine ⟨by dsimp only; decide, _, .refl, _, ⟨?_, rfl, by rw [linkSlot_eq], ?_, ?_⟩, ?_, ?_, ?_⟩
  · dsimp only; decide
  · rw [linkSlot_eq]; rfl
  · simp [calleeSaved, put_apply]
  · simp [put_apply]
  · spot_changes
  · constructor <;> x86_norm [low]

/-- After the call the helper fills in the object and copies the bytes. -/
theorem copyResume {a : Word} (code : Linked p m) (room : Room p sp) (top : r 4 = sp)
    (block : r 0 = a) (spill : Spilled m sp data n (((r 3).truncate 32).zeroExtend 64))
    (nonzero : a ≠ 0) (large : 28 < n) (small : n < 2 ^ 31)
    (read : UserSpan p.readable data n) (write : UserSpan p.writable a n)
    (apart : DisjointRead a n data n) :
    CheckedArrives p ⟨here + 420, r, f, m, fs⟩ (fun t =>
      t.pc = here + 504 ∧ t.fsBase = fs ∧ (∀ j ∈ 4 :: calleeSaved, t.regs j = r j) ∧ ∃ heap,
      Changes (spots sp [(8, 72)]) m heap ∧
      readLE heap (sp + 44#64) 4 = ((r 3).truncate 32).zeroExtend 64 ∧
      readLE heap (sp + 76#64) 4 = word (n + 29) ∧ readLE heap (sp + 48#64) 8 = a ∧
      readLE heap (sp + 56#64) 4 = word n ∧ ByteCopy heap t.mem a data n n) := by
  have linked := code
  have ex := (code .helper).2
  replace code := (code .helper).1
  simp only [Code.base, Code.image] at code ex
  have low := Counts.low (n := n) (by omega)
  have value := Counts.value (n := n) (by omega)
  obtain ⟨s8, s16, s24, s44⟩ := spill
  have live : (a == 0#64) = false := beq_eq_false_iff_ne.mpr nonzero
  have bound : (!decide (n < (BitVec.zeroExtend 64
      (BitVec.truncate 32 18446744073709551587#64)).toNat)) = false := by
    have : (BitVec.zeroExtend 64 (BitVec.truncate 32 18446744073709551587#64)).toNat =
      4294967267 := by decide
    rw [this]
    simp
    omega
  have more : word n + 29#64 = word (n + 29) := Counts.add n 29
  have low' := Counts.low (n := n + 29) (by omega)
  have differ := Counts.differ data (n := n) (by omega) (by omega)
  have zero : BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) = 0#64 := by decide
  x86_steps 7 code ex room [top, block, s8, s16, s24, low, value, live, bound, more, low', differ,
    Counts.distance, zero, ↓reduceIte, Bool.false_eq_true] 488
  generalize eq : storeLE 4 _ (sp + 76#64) (word (n + 29)) = heap
  have keep : Changes (spots sp [(8, 72)]) m heap := by
    rw [← eq]; spot_changes
  have h76 : readLE heap (sp + 76#64) 4 = word (n + 29) := by rw [← eq]; x86_norm [low']
  have h56 : readLE heap (sp + 56#64) 4 = word n := by rw [← eq]; x86_norm [low]
  have h48 : readLE heap (sp + 48#64) 8 = a := by rw [← eq]; x86_norm [low]
  have h44 : readLE heap (sp + 44#64) 4 = ((r 3).truncate 32).zeroExtend 64 := by
    rw [← eq]; x86_norm [s44]
  clear eq code
  have code := linked.changes keep (room.spots (by decide))
  refine ArrivesWith.mono (mode := some p) (copyLoop code (data := data) (slot := a) (n := n)
    (by rfl) (by simp [put_apply, block]) (by rfl) (by rfl) (by omega) (by omega)
    read write apart) ?_
  rintro t ⟨pc, tls, copied, kept⟩
  refine ⟨pc, tls, fun j mem => (kept j mem).trans ?_, heap, keep, h44, h76, h48, h56, copied⟩
  revert j
  simp [calleeSaved, put_apply]

end BtcLean.Impl.ISA.X86.CheckSig
