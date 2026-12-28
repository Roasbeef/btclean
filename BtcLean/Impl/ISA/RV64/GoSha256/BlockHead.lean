import BtcLean.Impl.ISA.Core.ShaDigest
import BtcLean.Impl.ISA.RV64.GoSha256.BlockLoop

/-!
  # The start of the loop in btcd's SHA-256 block function on RV64

  The function reaches the head of the loop with the chaining words in A0 to
  A7. The other registers point to the message, the frame and the round
  constants.

  Checked claims:

  * from such a state, the loop compresses the whole message and ends
-/

namespace BtcLean.Impl.ISA.RV64.GoSha256

open BtcLean.Impl.Btcd.RiscV (Word State Memory readLE)
open BtcLean.Impl.ISA.Reflect
open BtcLean.Impl.ISA.RV64.Reflect
open BtcLean.Impl.ISA.Core.Sha (chaining chaining_get block)
open Wide (Frozen Leads)

variable {p : Permissions} {lib : Library} {P : Places} {m : Memory} {r : Nat → Word}

/-- The registers at the head of the loop before the first block. -/
structure Start (P : Places) (m : Memory) (r : Nat → Word) : Prop where
  /-- The stack pointer. -/
  low : r 2 = P.low
  /-- The chaining words. -/
  words : ∀ j < 8, r (10 + j) = readLE m (P.state + BitVec.ofNat 64 (4 * j)) 4
  /-- The round constants. -/
  table : r 18 = constants.1
  /-- The slots for the message schedule. -/
  frame : r 19 = P.low + 8#64
  /-- The address of the chaining words. -/
  state : r 20 = P.state
  /-- The goroutine. -/
  routine : r 27 = P.routine
  /-- The end of the message. -/
  stop : r 28 = P.chunk + BitVec.ofNat 64 (64 * P.count)
  /-- The first block. -/
  chunk : r 29 = P.chunk

/-- The words and addresses before the first block. -/
def startAssignment (P : Places) (m : Memory) : Assignment where
  free k := if k ≤ 8 then (chaining m P.state)[k - 1]!.toBitVec
    else (block (P.words m) 0)[k - 9]!.toBitVec
  base b := match b with
    | 0 => 0
    | 1 => P.low
    | 2 => P.state
    | 3 => P.chunk
    | 4 => P.chunk + BitVec.ofNat 64 (64 * P.count)
    | _ => P.routine
  origin := rfl

private theorem start_stage : Stage P m 0 (startAssignment P m) where
  low := rfl
  state := rfl
  chunk := (BitVec.add_zero _).symm
  stop := rfl
  routine := rfl
  words k lt := by
    change ite _ _ _ = _
    rw [ite_eq_left (by omega), Nat.add_sub_cancel_left]
    rfl

private theorem start_block : HasBlock P m 0 (startAssignment P m) := by
  intro k lt
  change ite _ _ _ = _
  rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]

private theorem chaining_word {k : Nat} (lt : k < 8) : (chaining m P.state)[k]!.toBitVec =
    (readLE m (P.state + BitVec.ofNat 64 (4 * k)) 4).truncate 32 := by
  rw [chaining_get _ _ lt]

private theorem unknown_row (n j : Nat) :
    nth Cells.unknown j (List.replicate n (.whole .top)) = Cells.unknown := by
  induction n generalizing j with
  | zero => cases j <;> rfl
  | succ n ih =>
    cases j with
    | zero => rfl
    | succ j => exact ih j

private theorem start_regs (start : Start P m r) :
    loopStart.Registers setting.table (startAssignment P m) r := by
  intro i
  cases i with
  | zero =>
    change (0 : Word) = (startAssignment P m).base 0 + BitVec.ofNat 64 0
    rfl
  | succ i =>
    change (nth .top (i + 1) loopRegs).Holds _ _ (r (i + 1))
    by_cases lt : i + 1 < 32
    · rw [loopRegs, nth_map _ _ (x := i + 1) (by simp [lt])]
      generalize eq : i + 1 = k at lt
      by_cases word : 10 ≤ k ∧ k < 18
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le word.1
        rw [ite_eq_left word, show 10 + j - 9 = j + 1 by omega]
        change (r (10 + j)).truncate 32 = _
        rw [den_name table_opens (by decide) (by omega) (by omega), start.words j (by omega)]
        change _ = ite _ _ _
        rw [ite_eq_left (by omega), Nat.add_sub_cancel, chaining_word (by omega)]
      · rw [ite_eq_right word]
        have zero (a : Word) : a = a + BitVec.ofNat 64 0 := (BitVec.add_zero a).symm
        match k with
        | 0 => omega
        | 2 => exact start.low.trans (zero _)
        | 18 => exact start.table.trans (BitVec.zero_add _).symm
        | 19 => exact start.frame
        | 20 => exact start.state.trans (zero _)
        | 27 => exact start.routine.trans (zero _)
        | 28 => exact start.stop.trans (zero _)
        | 29 => exact start.chunk.trans (zero _)
        | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 => omega
        | 1 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 21 | 22 | 23 | 24 | 25 | 26 | k + 30 => trivial
    · rw [length_nth _ (by simpa [loopRegs] using lt)]
      trivial

/-- The state at the head of the loop fits its description. -/
private theorem start_holds (ready : P.Ready p m) (some : 0 < P.count) (start : Start P m r) :
    loopStart.Holds setting.table (startAssignment P m) setting.shapes ⟨4181038#64, r, m⟩ := by
  refine ⟨rfl, start_regs start, fun i s at_ j inside => ?_⟩
  match i, at_ with
  | 0, at_ =>
    change (nth _ j (List.replicate 8 (Cell.whole .top))).Holds _ _ _
    rw [unknown_row]
    trivial
  | 1, at_ =>
    obtain rfl : Shape.mk 2 0 32 8 true = s := by simpa [setting, blockShapes] using at_
    rw [Shape.read_view (by simp at inside ⊢; omega), Shape.start, start_stage.state,
      BitVec.add_zero]
    refine (pairs_holds (f := .name) (first := 1) (count := 4)).mpr (fun k small => ?_) j
      (by simp at inside; omega)
    rw [den_name table_opens (by decide) (by omega) (by omega), start_stage.words k (by omega)]
    exact (chaining_word (by omega)).symm
  | 2, at_ =>
    obtain rfl : Shape.mk 3 0 64 1 false = s := by simpa [setting, blockShapes] using at_
    rw [Shape.read_view (by simp at inside ⊢; omega), Shape.start, start_stage.chunk,
      BitVec.add_zero]
    refine (pairs_holds (f := .reversed) (first := 9) (count := 8)).mpr (fun k small => ?_) j
      (by simp at inside; omega)
    rw [den_reversed_name table_opens (by decide) (by omega) (by omega), start_block k (by omega),
      ← block_memory (v := ⟨0, r, m⟩) ready .refl some (by omega)]
  | 3, at_ =>
    obtain rfl : Shape.mk 0 constantsBase 256 8 false = s := by
      simpa [setting, blockShapes] using at_
    have base : (Shape.mk 0 constantsBase 256 8 false).start (startAssignment P m) =
        constants.1 := BitVec.zero_add _
    rw [Shape.read_view (by simp at inside ⊢; omega), base]
    refine (pairs_holds (f := fun i => .const BtcLean.Sha256.roundConstants[i]!.toNat) (first := 0)
      (count := 32)).mpr (fun k small => ?_) j
      (by simp at inside; omega)
    rw [ready.data.tableValue k (by omega), Nat.zero_add]
    simp [Assignment.den, Expr.den, Expr.const, Bits.den]
  | i + 4, at_ => simp [setting, blockShapes] at at_

/-- The loop compresses the whole message. -/
theorem loop (ready : P.Ready p m) (some : 0 < P.count) (start : Start P m r) :
    Leads p lib ⟨4181038#64, r, m⟩ (AtEnd p P m) := by
  have rest : ∀ (left i : Nat) (v : State), left + i + 1 = P.count → AtHead p P m i v →
      Leads p lib v (AtEnd p P m) := by
    intro left
    induction left with
    | zero =>
      intro i v last head
      refine (iteration ready (by omega) head).mono fun w done => ?_
      rwa [ite_eq_left (by omega)] at done
    | succ left ih =>
      intro i v more head
      refine (iteration ready (by omega) head).bind fun w next => ?_
      rw [ite_eq_right (by omega)] at next
      exact ih (i + 1) w (by omega) next
  exact rest (P.count - 1) 0 _ (by omega)
    ⟨.refl, _, start_stage, start_block, start_holds ready some start⟩

end BtcLean.Impl.ISA.RV64.GoSha256
