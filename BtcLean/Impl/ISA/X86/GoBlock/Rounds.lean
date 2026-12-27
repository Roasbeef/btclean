import BtcLean.Impl.ISA.Symbolic.Regions
import BtcLean.Impl.ISA.X86.GoBlock.Pass
import BtcLean.Impl.ISA.X86.Reflect.Pairs

/-!
  # The rounds of one block in btcd's block functions on x86-64

  Checked claims:

  * from any state before the rounds of a block, the function computes the
    working variables after the last round. Their sums with the old chaining
    words are the recorded new words
  * it only writes to its frame, and it keeps the old chaining words and the
    pointers
-/

namespace BtcLean.Impl.ISA.X86.GoBlock

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Reflect
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Impl.ISA.X86.Reflect
open Wide (reads writes user Within)

variable {run : PassRun} {p : Permissions} {lib : Library} {u : State}

/-- The words and addresses before the rounds. -/
def assignment (run : PassRun) (u : State) : Assignment where
  free k := if k ≤ run.words.length then (u.regs (nth 0 (k - 1) run.words)).truncate 32
    else reverse ((readLE u.mem (u.regs 3 +
      BitVec.ofNat 64 (4 * (k - (run.words.length + 1)))) 4).truncate 32)
  base b := match b with
    | 0 => 0
    | 1 => u.fsBase
    | 2 => u.regs 4
    | 3 => u.regs 3
    | b => u.regs (b - 100)
  origin := rfl

/-- What the code around a pass establishes. -/
structure PassCall (run : PassRun) (p : Permissions) (u : State) : Prop where
  /-- Control has reached the rounds. -/
  pc : u.pc = BitVec.ofNat 64 run.entry
  /-- The code is loaded. -/
  loaded : run.code.Loaded (user p) u.mem
  /-- The frame can be read and written. -/
  frame : Owned (reads p) (writes p) 1 (u.regs 4, run.frame)
  /-- The block can be read. -/
  chunk : Shown (reads p) 1 (u.regs 3, 64)
  /-- The block is not in the frame. -/
  gap : Apart (u.regs 4, run.frame) (u.regs 3, 64)
  /-- The tables of constants can be read, and they are not in the frame. -/
  tables : ∀ s ∈ run.tables, s.base = 0 ∧ s.align = 1 ∧ s.writable = false ∧
    Span (reads p) (BitVec.ofNat 64 s.offset) s.size ∧
      Apart (u.regs 4, run.frame) (BitVec.ofNat 64 s.offset, s.size)
  /-- The tables have their contents. -/
  rows : ∀ (A : Assignment) (i : Nat) (s : Shape), run.tables[i]? = some s → ∀ j, 8 * j < s.size →
    (nth Cells.unknown j (nth [] i run.rows)).Holds run.table A
      (readLE (s.view A u.mem) (BitVec.ofNat 64 (8 * j)) 8)

private theorem zero (a : Word) : a = a + BitVec.ofNat 64 0 := (BitVec.add_zero a).symm

private theorem kept_base (j : Nat) : (assignment run u).base (100 + j) = u.regs j := by
  rw [show 100 + j = 96 + j + 4 by omega]
  change u.regs (96 + j + 4 - 100) = _
  congr 1
  omega

private theorem place_some : ∀ (l : List Nat) (i first k : Nat), place i l first = some k →
    first ≤ k ∧ k < first + l.length ∧ nth 0 (k - first) l = i
  | [], _, _, _, h => by contradiction
  | j :: rest, i, first, k, h => by
    unfold place at h
    split at h
    · rename_i same
      cases h
      exact ⟨le_rfl, by simp, by rw [Nat.sub_self]; exact (Nat.eq_of_beq_eq_true same).symm⟩
    · obtain ⟨low, high, eq⟩ := place_some rest i (first + 1) k h
      refine ⟨by omega, by simp only [List.length_cons]; omega, ?_⟩
      rw [show k - first = k - (first + 1) + 1 by omega]
      exact eq

/-- A chaining word at the start. -/
theorem name_word {k : Nat} (lt : k < run.words.length) :
    (assignment run u).den run.table (.name (k + 1)) =
      (u.regs (nth 0 k run.words)).truncate 32 := by
  rw [den_name run.opens run.room (by omega) (by omega)]
  change ite _ _ _ = _
  rw [ite_eq_left (by omega), Nat.add_sub_cancel]

/-- A register has its description. -/
private theorem start_reg (i : Nat) :
    (startReg run.words i).Holds run.table (assignment run u) (u.regs i) := by
  unfold startReg
  split
  · exact zero _
  · exact zero _
  · split
    · rename_i k at_
      obtain ⟨low, high, eq⟩ := place_some _ _ _ _ at_
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' low
      have := name_word (run := run) (u := u) (k := k) (by omega)
      rw [Nat.add_sub_cancel] at eq
      rw [eq] at this
      exact this.symm
    · exact (kept_base i).symm.trans (zero _)

private theorem unknown_row (n j : Nat) :
    nth Cells.unknown j (List.replicate n (.whole .top)) = Cells.unknown := by
  induction n generalizing j with
  | zero => cases j <;> rfl
  | succ n ih =>
    cases j with
    | zero => rfl
    | succ j => exact ih j

private theorem reverse_twice (x : BitVec 32) : reverse (reverse x) = x := by
  unfold reverse
  bv_decide

/-- The state before the rounds fits its description. -/
private theorem PassCall.holds (call : PassCall run p u) :
    (passStart run.entry run.frame run.words run.rows).Holds run.table (assignment run u)
      (passShapes run.frame run.tables) u := by
  refine ⟨call.pc, fun i => ?_, trivial, fun i s at_ j inside => ?_, rfl⟩
  · change (nth Cells.unknown i ((List.range 49).map (startReg run.words))).Holds _ _ _
    by_cases lt : i < 49
    · rw [nth_map _ _ (x := i) (by simp [lt])]
      exact start_reg i
    · rw [length_nth _ (by simpa using lt)]
      trivial
  · match i, at_ with
    | 0, at_ =>
      change (nth _ j (List.replicate _ (Cell.whole .top))).Holds _ _ _
      rw [unknown_row]
      trivial
    | 1, at_ =>
      obtain rfl : Shape.mk 3 0 64 1 false = s := by simpa [passShapes] using at_
      rw [Shape.read_view (by simp at inside ⊢; omega), Shape.start, BitVec.add_zero]
      refine (pairs_holds (f := .reversed) (first := run.words.length + 1) (count := 8)).mpr
        (fun k small => ?_) j (by simp at inside; omega)
      rw [den_reversed_name run.opens run.room (by omega) (by omega)]
      change _ = reverse (ite _ _ _)
      rw [ite_eq_right (by omega), Nat.add_sub_cancel_left, reverse_twice]
      rfl
    | i + 2, at_ => exact call.rows _ i s at_ j inside

/-- The ranges have their places and permissions. -/
private theorem PassCall.layout (call : PassCall run p u) :
    Layout (assignment run u) (user (p.limit (Within [(u.regs 4, run.frame)])))
      (passShapes run.frame run.tables) := by
  have first : (Shape.mk 2 0 run.frame 1 true).start (assignment run u) = u.regs 4 :=
    (zero _).symm
  have second : (Shape.mk 3 0 64 1 false).start (assignment run u) = u.regs 3 := (zero _).symm
  have table {s : Shape} (mem : s ∈ run.tables) :
      s.start (assignment run u) = BitVec.ofNat 64 s.offset := by
    rw [Shape.start, (call.tables s mem).1, (assignment run u).origin]
    exact BitVec.zero_add _
  apply layout_within
  · intro s mem
    simp only [passShapes, List.mem_cons] at mem
    rcases mem with rfl | rfl | mem
    · rw [first]
      exact ⟨rfl, call.frame.read, fun _ => ⟨call.frame.write, .head _⟩⟩
    · rw [second]
      exact ⟨rfl, call.chunk.read, fun h => nomatch h⟩
    · obtain ⟨-, align, fixed, read, -⟩ := call.tables s mem
      rw [table mem, fixed]
      exact ⟨align, read, fun h => nomatch h⟩
  · refine .cons (fun s mem => ?_) (.cons (fun s mem writable => ?_) ?_)
    · intro _
      rw [first]
      simp only [List.mem_cons] at mem
      rcases mem with rfl | mem
      · rw [second]
        exact call.gap.reads
      · rw [table mem]
        exact (call.tables s mem).2.2.2.2.reads
    · rw [(call.tables s mem).2.2.1] at writable
      contradiction
    · refine List.pairwise_iff_forall_sublist.mpr fun {s r} sub writable => ?_
      have one := call.tables s (sub.subset (.head _))
      have two := call.tables r (sub.subset (.tail _ (.head _)))
      rw [one.2.2.1, two.2.2.1] at writable
      contradiction

/-- The old chaining word is still at its place. -/
def OldPlace.Kept (w : State) (x : BitVec 32) : OldPlace → Prop
  | .reg i => (w.regs i).truncate 32 = x
  | .slot o => (readLE w.mem (w.regs 4 + BitVec.ofNat 64 o) 4).truncate 32 = x

/-- The rounds of one block. -/
theorem PassCall.leads (call : PassCall run p u) :
    Wide.Leads p lib u fun w => w.pc = BitVec.ofNat 64 run.last.pc ∧ w.fsBase = u.fsBase ∧
      Changes [(u.regs 4, run.frame)] u.mem w.mem ∧ (∀ i ∈ keptRegs, w.regs i = u.regs i) ∧
      ∀ k < run.words.length,
        (nth (.reg 0) k run.olds).Kept w ((u.regs (nth 0 k run.words)).truncate 32) ∧
        (assignment run u).den run.table (nth (.const 0) k run.news) =
          (u.regs (nth 0 k run.words)).truncate 32 + (w.regs (nth 0 k run.words)).truncate 32 := by
  have fits : (Setting.mk run.table (passShapes run.frame run.tables) run.code).Fits
      (assignment run u) (p.limit (Within [(u.regs 4, run.frame)])) u.mem :=
    ⟨run.ready, call.layout, call.loaded.mapped, call.loaded.executable⟩
  refine (run.leads _ _ lib u fits call.holds).unlimited.mono fun w ⟨held, keep⟩ => ?_
  have same (i : Nat) (mem : i ∈ keptRegs) : w.regs i = u.regs i := by
    have h := List.all_eq_true.mp run.kept i mem
    simp only [Bool.and_eq_true] at h
    have fit := Cell.fits_holds h.1.1 (held.regs i)
    unfold startReg at fit
    split at fit
    · exact fit.trans (zero _).symm
    · exact fit.trans (zero _).symm
    · split at fit
      · rename_i at_
        rw [at_] at h
        exact absurd h.1.2 (by simp)
      · exact (fit.trans (zero _).symm).trans (kept_base i)
  refine ⟨held.pc, held.segment, Wide.changes_of_frozen keep, same, fun k lt => ⟨?_, ?_⟩⟩
  · have h := List.all_eq_true.mp run.old k (List.mem_range.mpr lt)
    simp only [Bool.and_eq_true] at h
    obtain ⟨has, place⟩ := h
    rw [← name_word lt]
    cases eq : nth (.reg 0) k run.olds with
    | reg i =>
      rw [eq] at has
      unfold OldPlace.has at has
      exact Cell.fits_holds has (held.regs i)
    | slot o =>
      rw [eq] at has place
      unfold OldPlace.has at has
      simp only [Bool.and_eq_true] at place
      have align := Nat.eq_of_beq_eq_true place.1
      have small := Nat.blt_eq.mp place.2
      have whole := run.whole
      have start : (Shape.mk 2 0 run.frame 1 true).start (assignment run u) = w.regs 4 :=
        (zero _).symm.trans (same 4 (by decide)).symm
      have cell := Cell.half_holds (held.cells 0 ⟨2, 0, run.frame, 1, true⟩ rfl (o / 8)
        (by dsimp only; omega)) (Nat.ble 4 (o % 8))
      have word := Half.fits_holds has cell
      rw [Shape.read_view (by dsimp only; omega)] at word
      have read := Cell.read_half w.mem ((Shape.mk 2 0 run.frame 1 true).start (assignment run u) +
        BitVec.ofNat 64 (8 * (o / 8))) (k := o % 8) (by omega) (by omega)
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 8 * (o / 8) + o % 8 = o by omega,
        start] at read
      rw [start] at word
      refine Eq.trans ?_ word
      change (readLE w.mem (w.regs 4 + BitVec.ofNat 64 o) 4).truncate 32 = _
      rw [read]
      exact (BitVec.setWidth_setWidth_of_le _ (by decide)).trans (BitVec.setWidth_eq _)
  · have h := List.all_eq_true.mp run.sums k (List.mem_range.mpr lt)
    unfold sumsTo at h
    split at h
    · rename_i e sum
      obtain ⟨x, value, sum⟩ := Result.of_bind sum
      rw [← Expr.eq_of_beq h, Assignment.den, Table.add_den run.ready sum]
      change Assignment.den _ _ _ + Assignment.den _ _ _ = _
      rw [name_word lt, Value.expr_low value (Cell.load_holds (held.regs _))]
    · contradiction

end BtcLean.Impl.ISA.X86.GoBlock
