import BtcLean.Impl.ISA.RV64.CoreSha256.Iteration

/-!
  # The entry of Core's SHA-256 block function

  Checked claims:

  * the function saves the registers of its caller, copies the chaining words
    and reaches the head of the loop
-/

namespace BtcLean.Impl.ISA.RV64.CoreSha256

open BtcLean.Impl.Btcd.RiscV (Word State readLE DisjointRead)
open BtcLean.Impl.ISA.Reflect
open BtcLean.Impl.ISA.RV64.Reflect
open BtcLean.Impl.ISA.Core.Sha (chaining progress block)

variable {p : Permissions} {lib : Library} {u : State} {cell guard : Word}

/-- The words and addresses at the entry. -/
def entryAssignment (u : State) (cell guard : Word) : Assignment where
  free k := if k ≤ 8 then (chaining u.mem (u.regs 10))[k - 1]!.toBitVec
    else (block (messageWords u) 0)[k - 9]!.toBitVec
  base b := match b with
    | 0 => 0
    | 1 => u.regs 2 - 640
    | 2 => u.regs 10
    | 3 => u.regs 11
    | 4 => u.regs 12
    | 5 => cell
    | 6 => guard
    | b => u.regs (b - 100)
  origin := rfl

private theorem entry_stage : Stage u cell guard 0 0 (entryAssignment u cell guard) where
  low := rfl
  state := rfl
  chunk := (BitVec.add_zero _).symm
  left := (BitVec.sub_zero _).symm
  cell := rfl
  guard := rfl
  kept j lt := by
    rw [show 100 + j = 93 + j + 7 by omega]
    change u.regs (93 + j + 7 - 100) = _
    congr 1
    omega
  words k lt := by
    change ite _ _ _ = _
    rw [ite_eq_left (by omega), Nat.add_sub_cancel_left]
    rfl

private theorem entry_block : HasBlock u 0 (entryAssignment u cell guard) := by
  intro k lt
  change ite _ _ _ = _
  rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]

private theorem chaining_word (u : State) {k : Nat} (lt : k < 8) :
    (chaining u.mem (u.regs 10))[k]!.toBitVec =
      (readLE u.mem (u.regs 10 + BitVec.ofNat 64 (4 * k)) 4).truncate 32 := by
  rw [getElem!_pos _ _ (by simpa [chaining] using lt)]
  simp [chaining]

private theorem unknown_row (n j : Nat) :
    nth Cells.unknown j (List.replicate n (.whole .top)) = Cells.unknown := by
  induction n generalizing j with
  | zero => cases j <;> rfl
  | succ n ih =>
    cases j with
    | zero => rfl
    | succ j => exact ih j

/-- The state at the entry fits its description. -/
private theorem entry_holds (call : TransformCall p u cell guard) :
    transformStart.Holds setting.table (entryAssignment u cell guard) setting.shapes u := by
  have stage : Stage u cell guard 0 0 (entryAssignment u cell guard) := entry_stage
  refine ⟨call.pc.trans (by rw [state_pcs.2.2.2.2]; rfl), fun i => ?_, fun i s at_ j inside => ?_⟩
  · cases i with
    | zero =>
      change (0 : Word) = (entryAssignment u cell guard).base 0 + BitVec.ofNat 64 0
      rw [(entryAssignment u cell guard).origin]
      rfl
    | succ i =>
      change (nth .top (i + 1) transformStart.regs).Holds _ _ (u.regs (i + 1))
      by_cases lt : i + 1 < 32
      · rw [transformStart, nth_map _ _ (x := i + 1) (by simp [lt])]
        generalize eq : i + 1 = k at lt
        match k with
        | 0 => omega
        | 2 =>
          change u.regs 2 = u.regs 2 - 640 + 640
          exact (BitVec.sub_add_cancel _ _).symm
        | 10 | 11 | 12 => exact (BitVec.add_zero _).symm
        | 1 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | k + 13 =>
          exact ((BitVec.add_zero _).trans (stage.kept _ lt)).symm
      · rw [length_nth _ (by simpa [transformStart] using lt)]
        trivial
  · match i, at_ with
    | 0, at_ =>
      change (nth _ j (List.replicate 80 (Cell.whole .top))).Holds _ _ _
      rw [unknown_row]
      trivial
    | 1, at_ =>
      obtain rfl : Shape.mk 2 0 32 8 true = s := by simpa [setting, transformShapes] using at_
      rw [Shape.read_view (by simp at inside ⊢; omega), Shape.start, stage.state, BitVec.add_zero]
      refine (pairs_holds (f := .name) (first := 1) (count := 4)).mpr (fun k small => ?_) j
        (by simp at inside; omega)
      rw [den_name table_opens (by decide) (by omega) (by omega), stage.words k (by omega)]
      exact (chaining_word u (by omega)).symm
    | 2, at_ =>
      obtain rfl : Shape.mk 3 0 64 1 false = s := by simpa [setting, transformShapes] using at_
      rw [Shape.read_view (by simp at inside ⊢; omega), Shape.start, stage.chunk, BitVec.add_zero]
      refine (pairs_holds (f := .reversed) (first := 9) (count := 8)).mpr (fun k small => ?_) j
        (by simp at inside; omega)
      rw [den_reversed_name table_opens (by decide) (by omega) (by omega),
        entry_block k (by omega), ← block_memory call (fun _ _ => rfl) call.some (by omega)]
    | 3, at_ =>
      obtain rfl : Shape.mk 0 0xd04a98 8 8 false = s := by
        simpa [setting, transformShapes] using at_
      obtain rfl : j = 0 := by simp at inside; omega
      rw [Shape.read_view (by simp), Shape.start, (entryAssignment u cell guard).origin]
      exact call.slot.2.trans (stage.cell.symm.trans (BitVec.add_zero _).symm)
    | 4, at_ =>
      obtain rfl : Shape.mk 5 0 8 8 false = s := by simpa [setting, transformShapes] using at_
      obtain rfl : j = 0 := by simp at inside; omega
      rw [Shape.read_view (by simp), Shape.start, stage.cell, BitVec.add_zero, BitVec.add_zero]
      exact call.guard.2.trans (stage.guard.symm.trans (BitVec.add_zero _).symm)
    | i + 5, at_ => simp [setting, transformShapes] at at_

/-- The function reaches the head of the loop. -/
theorem enter (call : TransformCall p u cell guard) (rev : ∀ q, Reverses q lib reverseEntry) :
    Served (p.limit (Changed u)) lib (AtHead p u cell guard 0) u := by
  have stage : Stage u cell guard 0 0 (entryAssignment u cell guard) := entry_stage
  refine (entry.leads _ _ lib u (stage.fits call rev call.some fun _ _ => rfl)
    (entry_holds call)).bind fun v ⟨at_, kept⟩ => ?_
  have count : v.regs 12 = u.regs 12 := by
    have := Value.fits_holds entry_count (at_.regs 12)
    exact this.trans (BitVec.add_zero _)
  have some : (v.regs 12 != 0) = true := by
    rw [count, bne_iff_ne]
    intro zero
    have := call.some
    rw [zero] at this
    exact absurd this (by decide)
  refine (Setting.branch_to (taken := true) (stage.fits call rev call.some kept) at_ state_pcs.1
    fetch_enter (by decide) (congrArg Option.some some) targets.1 entry_first).bind
    fun w ⟨at_, frame⟩ => ?_
  have kept' : Kept p u w := fun x out => (frame x out).trans (kept x out)
  refine (head.leads _ _ lib w (stage.fits call rev call.some kept') at_).mono
    fun x ⟨at_, frame'⟩ => ?_
  exact ⟨fun y out => (frame' y out).trans (kept' y out), _, stage, entry_block,
    Snapshot.fits_holds head_loop at_⟩

end BtcLean.Impl.ISA.RV64.CoreSha256
