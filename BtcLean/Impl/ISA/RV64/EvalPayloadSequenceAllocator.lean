import BtcLean.Impl.ISA.RV64.EvalPayloadSequenceSpill
import BtcLean.Impl.ISA.RV64.StackSpill

/-!
  # The two RV64 operator-new spills on a spare push

  The linked wrapper saves the incoming s0 and ra before the call
  to malloc. The replay supplies a non-null pointer there, leaving
  the saved words intact.

  Checked claims:
  * The checked allocator prefix reaches the linked call after both stores.
  * The checked return restores the registers and retains the live set
    needed for an in-place push.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Payload.Sequence

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open StackItems (Items withItems withRegion Contents Owned)

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop} {response : State → Option State}
  {base bias fn sp guard canary data stop cursor buf fresh ptr dest array addr a : Word}
  {r regs : Nat → Word} {m heap out : Memory} {s t u v : State} {cap count n k j : Nat}
  {token : Script.Token} {op : UInt8} {program tail rest suffix bytes : List UInt8}
  {items : Items} {tokens : List Script.Token}


open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Scan (Framed)

private def Saved (r regs : Nat → Word) (sp : Word) (m out : Memory) : Prop :=
  regs 2 = sp ∧ readLE out sp 8 = r 8 ∧ readLE out (sp + 8) 8 = r 1 ∧ Framed m out sp 16 ∧
    ∀ j, j ∈ [3, 4, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27] → regs j = r j

private theorem allocate
    (mapped : Text.Mapped base coreRV64OperatorNew m)
    (write : Span p.writable sp 16) (aligned : sp.toNat % 8 = 0)
    (stack : r 2 = sp + 16) (pos : r 10 ≠ 0) (ex : TextAccess p base coreRV64OperatorNew.size) :
    CheckedArrives p ⟨base, r, m⟩ (fun t =>
      t.pc = base + -0x7f704e ∧ t.regs 1 = base + 22 ∧ t.regs 10 = r 10 ∧
      Saved r t.regs sp m t.mem) := by
  have initial : Framed m m sp 16 := fun _ _ _ => rfl
  have safe := writableApart write ex.2
  rw [← BitVec.add_zero base]
  rv_block mapped
  iterate 2 rv_spill mapped safe stack write aligned
  rename_i now done
  rw [ite_eq_left (by simpa using pos)]
  rv_block now
  simp only [BitVec.reduceAdd, BitVec.reduceNeg]
  refine ⟨_, .refl, ?_, rfl, rfl, BitVec.add_zero _, ?_, ?_, done, ?_⟩
  · rw [Guard.aligned_add ex.1 (by decide)]
  · simpa only [BitVec.add_zero] using
      (DisjointRead.read_field (storeLE 8 m (sp + 0#64) (r 8)) sp 8#64 0#64 (r 1) 8 8
        (by decide)).trans (Scan.read_eight _ _ _)
  · exact Scan.read_eight _ _ _
  · intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> rfl

private theorem returned
    (mapped : Text.Mapped base coreRV64OperatorNew heap)
    (access : Span p.readable sp 16) (aligned : sp.toNat % 8 = 0)
    (stack : r 2 = sp + 16) (link : r 1 &&& ~~~1 = r 1)
    (saved : Saved r regs sp m heap) (nonzero : ptr ≠ 0)
    (ex : TextAccess p base coreRV64OperatorNew.size) :
    Returns p ⟨base + 22, put regs 10 ptr, heap⟩ (fun t =>
      t.pc = r 1 ∧ t.regs 10 = ptr ∧ t.mem = heap ∧
      ∀ j, j ∈ [2, 3, 4, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27] →
        t.regs j = r j) := by
  obtain ⟨top, s0, ra, _, callee⟩ := saved
  change RunToRetC (some p) _ _
  have exec : Need (some p) (fun p => TextAccess p base coreRV64OperatorNew.size) :=
    Need.some.mpr ex
  rv_block mapped
  rw [ite_eq_right (by simpa using nonzero)]
  rv_block mapped
  rw [top]
  refine ⟨Spend.rvSlot access aligned (by decide) (by decide) (by decide),
    ⟨aligned, by simpa using access.field 0 8 (by decide)⟩, ?_⟩
  rw [ra, link, s0]
  refine ⟨rfl, trivial, trivial, ?_⟩
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)
  all_goals simp (config := { decide := true }) (disch := decide) only
    [↓reduceIte, stack, callee]

private theorem savedWords (frame : Framed m heap (sp + -16) 16)
    (away : DisjointRead (sp + -16) 16 array (24 * count)) :
    Tokenizer.Keeps (withBuffer (during live sp) array (24 * count)) m heap := by
  intro a h
  have safe : 16 ≤ (a - (sp + -16)).toNat := by
    rcases h with ⟨_, gap⟩ | inside
    · exact gap
    have eq := away _ inside
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm array,
      BitVec.sub_add_cancel] at eq
    exact eq
  have gap : DisjointRead (sp + -16) 16 a 1 := by
    intro i hi
    have : i = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi)
    subst i
    rw [show BitVec.ofNat 64 0 = 0#64 by rfl, BitVec.add_zero]
    exact safe
  have same := frame a 1 gap
  rw [readByte, readByte] at same
  simpa [BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) same

/-- An actual operator-new call with the replay's non-null synthetic
malloc response saves both words and returns an admissible result.
All machine instructions before and after the malloc call are checked. -/
theorem linkedResponse
    (mapped : Text.Mapped (bias + coreRV64OperatorNewBase) coreRV64OperatorNew m)
    (ex : TextAccess p (bias + coreRV64OperatorNewBase) coreRV64OperatorNew.size)
    (read : Span p.readable (sp + -112) 112)
    (write : Span p.writable (sp + -112) 112)
    (aligned : (sp + -112).toNat % 16 = 0)
    (top : r 2 = sp) (even : r 1 &&& ~~~1 = r 1) (arg : r 10 = word n)
    (pos : 0 < n) (bound : n ≤ 520)
    (away : DisjointRead (sp + -112) 112 array (24 * count))
    (alloc : Heap.Fresh (withBuffer live array (24 * count)) p.readable p.writable 0 0 ptr n) :
    let start : State := ⟨bias + coreRV64OperatorNewBase, r, m⟩
    ∃ call, CheckedTrace p start call ∧ call.pc = bias + 0x616c0 ∧
      call.regs 1 = bias + coreRV64OperatorNewBase + 22 ∧ call.regs 10 = word n ∧
      call.regs 2 = sp + -16 ∧ readLE call.mem (sp + -16) 8 = r 8 ∧
      readLE call.mem (sp + -8) 8 = r 1 ∧
      Returns p ⟨call.regs 1, put call.regs 10 ptr, call.mem⟩ (fun t =>
        t.mem = call.mem ∧ t.regs 10 = ptr ∧
        GetOp.Resumes (withBuffer (during live sp) array (24 * count)) start t ∧
        Heap.Fresh (withBuffer live array (24 * count)) p.readable p.writable 0 0
          (t.regs 10) n) := by
  have reads := read.field 96 16 (by decide)
  have writes := write.field 96 16 (by decide)
  rw [BitVec.add_assoc] at reads writes
  have stack : r 2 = sp + -16 + 16 := by
    rw [top, BitVec.add_assoc, show (-16 : Word) + 16 = 0#64 by decide, BitVec.add_zero]
  have slot : (sp + -16).toNat % 8 = 0 := by
    have := callerAligned aligned
    rw [BitVec.toNat_add, show (-16 : Word).toNat = 18446744073709551600 by rfl]
    omega
  have nonzero : r 10 ≠ 0 := by
    intro h
    have eq := congrArg BitVec.toNat (arg.symm.trans h)
    simp [word] at eq
    omega
  obtain ⟨call, run, dest, ret, size, saved⟩ := allocate mapped writes slot stack nonzero ex
  have target : call.pc = bias + 0x616c0 := by rw [dest, BitVec.add_assoc]; rfl
  refine ⟨call, run, target, ret, size.trans arg, saved.1, saved.2.1, ?_, ?_⟩
  · have ra := saved.2.2.1
    rw [BitVec.add_assoc] at ra
    exact ra
  rw [ret]
  obtain ⟨before, t, steps, dec, last, pc, val, mem, restore⟩ :=
    returned (run.mapped mapped ex.2) reads slot stack even saved alloc.1.1 ex
  have short := away.storeField 96 16 (by decide)
  rw [BitVec.add_assoc] at short
  have keep := savedWords (live := live) (count := count) saved.2.2.2.1 short
  rw [← mem] at keep
  exact ⟨before, t, steps, dec, last, mem, val, ⟨pc, restore, keep⟩, val.symm ▸ alloc⟩

end BtcLean.Impl.ISA.RV64.Eval.Payload.Sequence
