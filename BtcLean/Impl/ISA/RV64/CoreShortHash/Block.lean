import BtcLean.Impl.ISA.RV64.CoreShortHash.BlockCall
import BtcLean.Impl.ISA.RV64.Reflect.Return

/-!
  # The block functions of SHA-1 and RIPEMD-160 on RV64

  Checked claims:

  * a block function returns to its caller with the chaining words after the
    block
  * it restores the stack pointer and the saved registers
  * it only changes the chaining words and its frame
-/

namespace BtcLean.Impl.ISA.RV64.CoreShortHash

open BtcLean.Impl.Btcd.RiscV (Word State readLE)
open BtcLean.Impl.ISA.Core (ShortHash)
open BtcLean.Impl.ISA.Core.ShortHash (chaining chaining_get block block_size rounds_one
  rounds_size)
open BtcLean.Impl.ISA.Core.Sha (slice)
open BtcLean.Impl.ISA.Reflect
open BtcLean.Impl.ISA.RV64.Reflect

variable {h : ShortHash} {run : BlockRun h} {p : Permissions} {lib : Library} {u v : State}
  {cell : Word}

/-- The state when a block function returns. -/
def Compressed (h : ShortHash) (u v : State) : Prop :=
  v.pc = u.regs 1 ∧ (∀ j ∈ saved, v.regs j = u.regs j) ∧
    chaining v.mem (u.regs 10) =
      h.rounds (chaining u.mem (u.regs 10)) (slice u.mem (u.regs 11) 64)

/-- The recorded words have the values of the new chaining words. -/
private theorem new_words (run : BlockRun h) (u : State) (cell : Word) :
    Words run.table (entryAssignment h run.frame u cell)
      (h.compress (chaining u.mem (u.regs 10)) (block (h.words (slice u.mem (u.regs 11) 64)) 0))
      run.news := by
  refine compress_run run.ready ?_ ?_ run.compressed
  · refine names_words run.opens (by decide) (by decide) (by decide) (by simp [chaining])
      fun k lt => ?_
    change ite _ _ _ = _
    rw [ite_eq_left (by omega), Nat.add_sub_cancel_left]
  · refine names_words run.opens (by decide) (by decide) (by decide) (block_size _ _)
      fun k lt => ?_
    change ite _ _ _ = _
    rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]

/-- A linked block function computes the compression function of its hash. -/
theorem block_served (call : BlockCall run p u cell) (rev : ∀ q, Reverses q lib reverseEntry) :
    Served p lib (fun v => Compressed h u v ∧
      Changes [(u.regs 2 - BitVec.ofNat 64 run.frame, run.frame), (u.regs 10, 20)]
        u.mem v.mem) u := by
  suffices Served (p.limit (Changed run.frame u)) lib (fun v => Compressed h u v ∧
      ∀ x, ¬(p.limit (Changed run.frame u)).writable x → v.mem x = u.mem x) u by
    refine Served.unlimited (part := Changed run.frame u) (this.mono fun v ⟨back, kept⟩ =>
      ⟨back, fun x out => kept x fun ⟨_, inside⟩ => ?_⟩)
    rcases inside with low | high
    · exact absurd low (Nat.not_lt.mpr (out _ (.head _)))
    · exact absurd high (Nat.not_lt.mpr (out _ (.tail _ (.head _))))
  obtain ⟨d, width, test⟩ := run.test
  obtain ⟨width', back⟩ := run.back
  refine (run.first _ _ lib u (call.fits rev fun _ _ => rfl) call.holds).bind
    fun w ⟨at_, kept⟩ => ?_
  have equal : (w.regs 15 != 0) = false := by
    rw [show w.regs 15 = 0 from
      Value.constant_holds rfl (Value.fits_holds run.guard (at_.regs 15))]
    rfl
  refine (Setting.branch_to (taken := false) (call.fits rev kept) at_ rfl test run.even.1
    (congrArg some equal) run.next run.same).bind fun x ⟨at_, frame⟩ => ?_
  have kept' x' (out : ¬(p.limit (Changed run.frame u)).writable x') : x.mem x' = u.mem x' :=
    (frame x' out).trans (kept x' out)
  refine (run.second _ _ lib x (call.fits rev kept') at_).bind fun y ⟨at_, frame'⟩ => ?_
  have kept'' x' (out : ¬(p.limit (Changed run.frame u)).writable x') : y.mem x' = u.mem x' :=
    (frame' x' out).trans (kept' x' out)
  obtain ⟨top, regs⟩ := Bool.and_eq_true_iff.mp run.regs
  rw [List.all_eq_true] at regs
  have caller {j : Nat} (mem : j ∈ [1, 3, 4, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]) :
      Btcd.RiscV.reg y.regs j = u.regs j :=
    ((Value.fits_holds (regs j mem) (at_.regs j)).trans (BitVec.add_zero _)).trans
      (entry_kept h run.frame u cell j)
  have ra := entry_kept h run.frame u cell 1
  refine (Setting.back (call.fits rev kept'') at_ rfl back run.even.2 run.link
    (by rw [ra]; exact call.link)).mono fun z eq => ?_
  subst eq
  refine ⟨⟨ra, fun j mem => ?_, ?_⟩, kept''⟩
  · by_cases two : j = 2
    · subst two
      exact (Value.fits_holds top (at_.regs 2)).trans (BitVec.sub_add_cancel _ _)
    · have mem' : j ∈ [1, 3, 4, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27] := by
        simp only [saved, List.mem_cons, List.not_mem_nil, or_false] at mem ⊢
        omega
      have := caller mem'
      cases j with
      | zero => simp at mem'
      | succ j => exact this
  · have row : ∀ j < 3, (nth Cells.unknown j
        (five (fun i => nth (.const 0) i run.news) 0)).Holds run.table
          (entryAssignment h run.frame u cell)
          (readLE ((Shape.mk 2 0 20 8 true).view (entryAssignment h run.frame u cell) y.mem)
            (0#64 + BitVec.ofNat 64 (8 * j)) 8) := by
      intro j lt
      rw [BitVec.zero_add]
      exact Cells.fitsRow_holds run.state j (at_.cells 1 ⟨2, 0, 20, 8, true⟩ rfl j (by simp; omega))
    have words := new_words run u cell
    have size := rounds_size h (state := chaining u.mem (u.regs 10)) (by simp [chaining])
      (slice u.mem (u.regs 11) 64)
    rw [rounds_one] at size ⊢
    refine Array.ext (by rw [size]; simp [chaining]) fun k lt lt' => ?_
    have small : k < 5 := by simpa [chaining] using lt
    have word := five_holds.mp row k small
    rw [BitVec.zero_add, Shape.read_view (by simp; omega), Shape.start, Nat.zero_add,
      words.den k,
      getElem!_pos (h.compress _ _) k lt'] at word
    simp only [chaining, Array.getElem_ofFn]
    refine (congrArg UInt32.ofBitVec (Eq.trans ?_ word))
    exact congrArg (fun a => (readLE y.mem (a + BitVec.ofNat 64 (4 * k)) 4).truncate 32)
      (BitVec.add_zero _).symm

end BtcLean.Impl.ISA.RV64.CoreShortHash
