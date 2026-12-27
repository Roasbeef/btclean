import BtcLean.Impl.ISA.Changes
import BtcLean.Impl.ISA.RV64.CoreSha256.Entry

/-!
  # Core's SHA-256 block function

  The linked RV64 code of `sha256::Transform` computes the compression
  function in `BtcLean/Crypto` for each block of a message.

  Checked claims:

  * the function returns to its caller with the chaining words after all blocks
  * it restores the stack pointer and the saved registers
  * it only changes the chaining words and 640 bytes below the stack pointer
-/

namespace BtcLean.Impl.ISA.RV64.CoreSha256

open BtcLean.Impl.Btcd.RiscV (Word State readLE DisjointRead)
open BtcLean.Impl.ISA.Reflect
open BtcLean.Impl.ISA.RV64.Reflect
open BtcLean.Impl.ISA.Core.Sha (chaining rounds)

variable {p : Permissions} {lib : Library} {u v : State} {cell guard : Word}

/-- The state when the block function returns. -/
def Compressed (u v : State) : Prop :=
  v.pc = u.regs 1 ∧ (∀ j ∈ saved, v.regs j = u.regs j) ∧
    chaining v.mem (u.regs 10) =
      rounds (chaining u.mem (u.regs 10)) (ShaReply.argument u.mem (u.regs 11) (64 * u.regs 12))

/-- The last part of the function restores the registers and returns. -/
theorem finish (call : TransformCall p u cell guard) (rev : ∀ q, Reverses q lib reverseEntry)
    (done : AtEnd p u cell guard v) :
    Served (p.limit (Changed u)) lib (fun w => Compressed u w ∧ Kept p u w) v := by
  obtain ⟨kept, A, stage, held⟩ := done
  have lt : (u.regs 12).toNat - 1 < (u.regs 12).toNat := by
    have := call.some
    omega
  refine (compared.leads A _ lib v (stage.fits call rev lt kept) held).bind
    fun w ⟨at_, frame⟩ => ?_
  have kept' : Kept p u w := fun x out => (frame x out).trans (kept x out)
  have zero : w.regs 15 = 0 :=
    Value.constant_holds rfl (Value.fits_holds compared_guard (at_.regs 15))
  have equal : (w.regs 15 != 0) = false := by
    rw [zero]
    rfl
  refine (Setting.branch_to (taken := false) (stage.fits call rev lt kept') at_ state_pcs.2.2.1
    fetch_guard (by decide) (congrArg some equal) targets.2.2.2 compared_restore).bind
    fun x ⟨at_, frame'⟩ => ?_
  have kept'' : Kept p u x := fun y out => (frame' y out).trans (kept' y out)
  refine (restored.leads A _ lib x (stage.fits call rev lt kept'') at_).bind
    fun y ⟨at_, frame''⟩ => ?_
  have kept3 : Kept p u y := fun z out => (frame'' z out).trans (kept'' z out)
  obtain ⟨top, regs⟩ := Bool.and_eq_true_iff.mp restored_regs
  rw [List.all_eq_true] at regs
  have caller {j : Nat} (mem : j ∈ [1, 3, 4, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]) :
      Btcd.RiscV.reg y.regs j = u.regs j := by
    have old := Value.fits_holds (regs j mem) (at_.regs j)
    have small : j < 32 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      omega
    exact (old.trans (BitVec.add_zero _)).trans (stage.kept j small)
  have ra : A.base 101 = u.regs 1 := stage.kept 1 (by decide)
  refine (Setting.back (stage.fits call rev lt kept3) at_ state_pcs.2.2.2.1 fetch_return
    (by decide) restored_link (by rw [ra]; exact call.link)).mono fun z eq => ?_
  subst eq
  refine ⟨⟨ra, fun j mem => ?_, ?_⟩, kept3⟩
  · by_cases two : j = 2
    · subst two
      refine (Value.fits_holds top (at_.regs 2)).trans ?_
      rw [stage.low]
      exact BitVec.sub_add_cancel _ _
    · have mem' : j ∈ [1, 3, 4, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27] := by
        simp only [saved, List.mem_cons, List.not_mem_nil, or_false] at mem ⊢
        omega
      have := caller mem'
      cases j with
      | zero => simp at mem'
      | succ j => exact this
  · have row : ∀ j < 4, (nth Cells.unknown j (pairs .name 1 4)).Holds setting.table A
        (readLE y.mem (u.regs 10 + BitVec.ofNat 64 (8 * j)) 8) := by
      intro j lt
      have cell := at_.cells 1 ⟨2, 0, 32, 8, true⟩ rfl j (by simp; omega)
      rw [Shape.read_view (by simp; omega), Shape.start, stage.state, BitVec.add_zero] at cell
      exact Cells.fitsRow_holds restored_state j cell
    have words := pairs_holds.mp row
    have size : (stateAfter u (u.regs 12).toNat).size = 8 :=
      Core.Sha.progress_size (by simp [chaining]) _
    have all : rounds (chaining u.mem (u.regs 10))
        (ShaReply.argument u.mem (u.regs 11) (64 * u.regs 12)) =
          stateAfter u (u.regs 12).toNat := by
      rw [← Core.Sha.progress_all, stateAfter, messageWords]
      congr 1
      simp only [ShaReply.argument, List.length_ofFn, message_size call]
      omega
    rw [all]
    apply Array.ext (by simp [chaining, size])
    intro k _ inside
    rw [size] at inside
    have word := words k (by omega)
    rw [den_name table_opens (by decide) (by omega) (by omega), stage.words k inside,
      getElem!_pos _ _ (by omega)] at word
    simp only [chaining, Array.getElem_ofFn]
    exact congrArg UInt32.ofBitVec word

/-- The linked block function computes the compression function for each block. -/
theorem transform (call : TransformCall p u cell guard)
    (rev : ∀ q, Reverses q lib reverseEntry) :
    Served p lib (fun v => Compressed u v ∧
      Changes [(u.regs 2 - 640, 640), (u.regs 10, 32)] u.mem v.mem) u := by
  have loop_ : ∀ (left i : Nat) (v : State), left + i + 1 = (u.regs 12).toNat →
      AtHead p u cell guard i v →
      Served (p.limit (Changed u)) lib (fun w => Compressed u w ∧ Kept p u w) v := by
    intro left
    induction left with
    | zero =>
      intro i v last head
      refine (iteration call rev (by omega) head).bind fun w done => ?_
      rw [ite_eq_left (by omega)] at done
      exact finish call rev done
    | succ left ih =>
      intro i v more head
      refine (iteration call rev (by omega) head).bind fun w next => ?_
      rw [ite_eq_right (by omega)] at next
      exact ih (i + 1) w (by omega) next
  have some := call.some
  refine Served.unlimited (part := Changed u) (((enter call rev).bind fun v head =>
    loop_ ((u.regs 12).toNat - 1) 0 v (by omega) head).mono fun v ⟨back, kept⟩ => ⟨back, ?_⟩)
  intro x out
  refine kept x fun ⟨_, inside⟩ => ?_
  rcases inside with low | high
  · exact absurd low (Nat.not_lt.mpr (out (u.regs 2 - 640, 640) (by simp)))
  · exact absurd high (Nat.not_lt.mpr (out (u.regs 10, 32) (by simp)))

end BtcLean.Impl.ISA.RV64.CoreSha256
