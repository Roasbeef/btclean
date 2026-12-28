import BtcLean.Impl.ISA.Core.ShortHashWords
import BtcLean.Impl.ISA.Symbolic.Regions
import BtcLean.Impl.ISA.X86.GoRipemd160.BlockData
import BtcLean.Impl.ISA.X86.Reflect.Pairs
import BtcLean.Impl.ISA.X86.Wide.Tactic

/-!
  # The rounds of btcd's RIPEMD-160 block function on x86-64

  Checked claims:

  * from any state before the rounds of a block, the function replaces the
    chaining words by the result of the compression function in `BtcLean/Crypto`
  * it writes to no other bytes outside its frame, and it keeps the pointers in
    registers
-/

namespace BtcLean.Impl.ISA.X86.GoRipemd160

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core (ShortHash)
open BtcLean.Impl.ISA.Core.ShortHash (chaining chaining_get)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.GoRipemd160 (tableEntries)
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.Reflect
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Impl.ISA.X86.Reflect
open Wide (reads writes user Within)

/-- The register of a chaining word. -/
def word (k : Nat) : Nat := match k with
  | 0 => 6
  | k + 1 => 8 + k

variable {p : Permissions} {lib : Library} {m : Memory} {r : Nat → Word} {b : Array UInt32}
  {f : Flags} {fs : Word}

/-- The words and addresses before the rounds. -/
def assignment (fs : Word) (r : Nat → Word) (m : Memory) (b : Array UInt32) : Assignment where
  free k := if k ≤ 5 then (chaining m (r 0))[k - 1]!.toBitVec else b[k - 6]!.toBitVec
  base b := match b with
    | 0 => 0
    | 1 => fs
    | 2 => r 4
    | 3 => r 0
    | b => r (b - 100)
  origin := rfl

private theorem zero (a : Word) : a = a + BitVec.ofNat 64 0 := (BitVec.add_zero a).symm

/-- What the caller knows before the rounds of a block. -/
structure Ready (p : Permissions) (m : Memory) (r : Nat → Word) (b : Array UInt32) : Prop where
  /-- The code and the tables. -/
  data : BlockData p m
  /-- The words of the block can be read. -/
  words : Shown (reads p) 1 (r 4 + 4#64, 64)
  /-- The first slot can be written. -/
  slot : Owned (reads p) (writes p) 1 (r 4 + 68#64, 4)
  /-- The other slots can be written. -/
  slots : Owned (reads p) (writes p) 1 (r 4 + 72#64, 64)
  /-- The saved address can be read. -/
  spill : Shown (reads p) 1 (r 4 + 152#64, 8)
  /-- The chaining words can be written. -/
  state : Owned (reads p) (writes p) 1 (r 0, 20)
  /-- They are not in the frame. -/
  gap : Apart (r 0, 20) (r 4, 160)
  /-- The saved address of the chaining words. -/
  saved : readLE m (r 4 + 152#64) 8 = r 0
  /-- The chaining words are in registers. -/
  low : ∀ k < 5, (r (word k)).truncate 32 = (chaining m (r 0))[k]!.toBitVec
  /-- The block has sixteen words. -/
  size : b.size = 16
  /-- They are in the frame. -/
  block : ∀ k < 16, (readLE m (r 4 + 4#64 + BitVec.ofNat 64 (4 * k)) 4).truncate 32 =
    b[k]!.toBitVec

/-- The ranges that the rounds can change. -/
def passWrites (r : Nat → Word) : List (Word × Nat) :=
  [(r 4 + 68#64, 4), (r 4 + 72#64, 64), (r 0, 20)]

private theorem name_word {k : Nat} (lt : k < 5) :
    (chaining m (r 0))[k]!.toBitVec = (assignment fs r m b).den setting.table (.name (k + 1)) := by
  rw [den_name table_opens (by decide) (by omega) (by omega)]
  change _ = ite _ _ _
  rw [ite_eq_left (by omega), Nat.add_sub_cancel]

private theorem kept_base (j : Nat) : (assignment fs r m b).base (100 + j) = r j := by
  rw [show 100 + j = 96 + j + 4 by omega]
  change r (96 + j + 4 - 100) = _
  congr 1
  omega

private theorem start_reg (ready : Ready p m r b) (i : Nat) :
    (startReg i).Holds setting.table (assignment fs r m b) (r i) := by
  have holds (k : Nat) (lt : k < 5) : (Cell.whole (.word .loose (.name (k + 1)))).Holds
      setting.table (assignment fs r m b) (r (word k)) := (ready.low k lt).trans (name_word lt)
  match i with
  | 0 => exact zero (r 0)
  | 4 => exact zero (r 4)
  | 6 => exact holds 0 (by decide)
  | 8 => exact holds 1 (by decide)
  | 9 => exact holds 2 (by decide)
  | 10 => exact holds 3 (by decide)
  | 11 => exact holds 4 (by decide)
  | 1 | 2 | 3 | 5 | 7 | i + 12 => exact (kept_base _).symm.trans (zero _)

private theorem unknown_row (n j : Nat) :
    nth Cells.unknown j (List.replicate n (.whole .top)) = Cells.unknown := by
  induction n generalizing j with
  | zero => cases j <;> rfl
  | succ n ih =>
    cases j with
    | zero => rfl
    | succ j => exact ih j

private theorem table_row {t : Table} {A : Assignment} {k : Nat} {x : Word} {l : List Nat}
    (lt : k < l.length) (value : x = BitVec.ofNat 64 (nth 0 k l)) :
    (nth Cells.unknown k (l.map fun k => Cell.whole (.addr 0 k))).Holds t A x := by
  induction l generalizing k with
  | nil => exact absurd lt (Nat.not_lt_zero _)
  | cons e l ih =>
    cases k with
    | zero =>
      change x = A.base 0 + BitVec.ofNat 64 e
      rw [A.origin]
      exact value.trans (BitVec.zero_add _).symm
    | succ k => exact ih (by simpa using lt) value

/-- The state before the rounds fits its description. -/
private theorem start_holds (ready : Ready p m r b) :
    blockStart.Holds setting.table (assignment fs r m b) blockShapes
      ⟨0x777c65#64, r, f, m, fs⟩ := by
  refine ⟨rfl, fun i => ?_, trivial, fun i s at_ j inside => ?_, rfl⟩
  · change (nth Cells.unknown i ((List.range 49).map startReg)).Holds _ _ _
    by_cases lt : i < 49
    · rw [nth_map _ _ (x := i) (by simp [lt])]
      exact start_reg ready i
    · rw [length_nth _ (by simpa using lt)]
      trivial
  match i, at_ with
  | 0, at_ =>
    obtain rfl : Shape.mk 2 4 64 1 false = s := by simpa [blockShapes] using at_
    rw [Shape.read_view (by simp at inside ⊢; omega)]
    refine (pairs_holds (f := .name) (first := 6) (count := 8)).mpr (fun k small => ?_) j
      (by simp at inside; omega)
    rw [den_name table_opens (by decide) (by omega) (by omega)]
    refine (ready.block k (by omega)).trans ?_
    change _ = ite _ _ _
    rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]
  | 1, at_ =>
    change (nth _ j (List.replicate 1 (Cell.whole .top))).Holds _ _ _
    rw [unknown_row]
    trivial
  | 2, at_ =>
    change (nth _ j (List.replicate _ (Cell.whole .top))).Holds _ _ _
    rw [unknown_row]
    trivial
  | 3, at_ =>
    obtain rfl : Shape.mk 2 0x98 8 1 false = s := by simpa [blockShapes] using at_
    obtain rfl : j = 0 := by simp at inside; omega
    rw [Shape.read_view (by simp)]
    exact ((congrArg (readLE m · 8) (BitVec.add_zero _)).trans ready.saved).trans (zero _)
  | 4, at_ =>
    obtain rfl : Shape.mk 3 0 20 1 true = s := by simpa [blockShapes] using at_
    have row := (five_holds (t := setting.table) (A := assignment fs r m b)
      (m := (Shape.mk 3 0 20 1 true).view (assignment fs r m b) m) (a := 0#64)
      (f := .name) (first := 1)).mpr (fun k small => ?_) j (by simp at inside; omega)
    · rwa [BitVec.zero_add] at row
    rw [BitVec.zero_add, Shape.read_view (by simp; omega), Shape.start, Nat.add_comm 1 k,
      ← name_word small, chaining_get _ _ small]
    exact congrArg (fun a => (readLE m (a + BitVec.ofNat 64 (4 * k)) 4).truncate 32)
      (BitVec.add_zero _)
  | 5, at_ =>
    obtain rfl : Shape.mk 0 tablesBase 2560 1 false = s := by simpa [blockShapes] using at_
    have base : (Shape.mk 0 tablesBase 2560 1 false).start (assignment fs r m b) = tables.1 :=
      BitVec.zero_add _
    have lt : j < 320 := by simp at inside; omega
    have size : tableEntries.length = 320 := by decide +kernel
    rw [Shape.read_view (by simp; omega), base]
    exact table_row (l := tableEntries) (size ▸ lt) (ready.data.tableValue j lt)
  | i + 6, at_ => simp [blockShapes] at at_

private theorem layout (ready : Ready p m r b) :
    Layout (assignment fs r m b) (user (p.limit (Within (passWrites r)))) blockShapes := by
  have table : (Shape.mk 0 tablesBase 2560 1 false).start (assignment fs r m b) = tables.1 :=
    BitVec.zero_add _
  have state : (Shape.mk 3 0 20 1 true).start (assignment fs r m b) = r 0 := (zero _).symm
  have words : (Shape.mk 2 4 64 1 false).start (assignment fs r m b) = r 4 + 4#64 := rfl
  have slot : (Shape.mk 2 0x44 4 1 true).start (assignment fs r m b) = r 4 + 68#64 := rfl
  have slots : (Shape.mk 2 0x48 0x40 1 true).start (assignment fs r m b) = r 4 + 72#64 := rfl
  have spill : (Shape.mk 2 0x98 8 1 false).start (assignment fs r m b) = r 4 + 152#64 := rfl
  have one : (r 4 + 68#64, 4) ∈ passWrites r := .head _
  have two : (r 4 + 72#64, 64) ∈ passWrites r := .tail _ (.head _)
  have three : (r 0, 20) ∈ passWrites r := .tail _ (.tail _ (.head _))
  have gap := ready.gap
  apply layout_within
  · simp only [blockShapes, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true, table, state, words, slot, slots, spill, one, two, three, true_and, true_implies,
      Bool.false_eq_true]
    exact ⟨ready.words.read, ⟨ready.slot.read, ready.slot.write⟩,
      ⟨ready.slots.read, ready.slots.write⟩, ready.spill.read,
      ⟨ready.state.read, ready.state.write⟩, ready.data.table.read⟩
  · simp only [blockShapes, List.pairwise_cons, List.forall_mem_cons, List.not_mem_nil,
      false_implies, implies_true, and_true, Separate, table, state, words, slot, slots, spill,
      Bool.or_true, Bool.or_false, Bool.true_or, Bool.false_eq_true, true_implies, true_and,
      List.Pairwise.nil]
    have fixed {a : Word} {n : Nat} (own : RV64.Span (writes p) a n) : Apart (a, n) tables :=
      apart_fixed (u := (a, n)) ready.data.tableFixed own (fun _ h => h) fun _ h => h
    have reads {a b : Word} {i j : Nat} (h : Apart (a, i) (b, j)) :
        Btcd.RiscV.DisjointRead a i b j := h.reads
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
    all_goals apply reads
    all_goals first
      | exact fixed ready.slot.write
      | exact fixed ready.slots.write
      | exact fixed ready.state.write
      | region

private theorem new_words (ready : Ready p m r b) : Words setting.table (assignment fs r m b)
    (ShortHash.ripemd160.compress (chaining m (r 0)) b) news := by
  refine Ripemd160.compress_run table_ready ?_ ?_ news_eq
  · refine names_words table_opens (by decide) (by decide) (by decide) (by simp [chaining])
      fun k lt => ?_
    change ite _ _ _ = _
    rw [ite_eq_left (by omega), Nat.add_sub_cancel_left]
  · refine names_words table_opens (by decide) (by decide) (by decide) ready.size fun k lt => ?_
    change ite _ _ _ = _
    rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]

/-- The rounds of one block. -/
theorem leads_pass (ready : Ready p m r b) :
    Wide.Leads p lib ⟨0x777c65#64, r, f, m, fs⟩ fun w => w.pc = 0x777bd9#64 ∧ w.fsBase = fs ∧
      Changes (passWrites r) m w.mem ∧ Keeps keptRegs w.regs r ∧
      chaining w.mem (r 0) = ShortHash.ripemd160.compress (chaining m (r 0)) b := by
  have fits : setting.Fits (assignment fs r m b) (p.limit (Within (passWrites r))) m :=
    ⟨table_ready, layout ready, ready.data.code.mapped, ready.data.code.executable⟩
  refine (last.leads _ _ lib ⟨0x777c65#64, r, f, m, fs⟩ fits
    (start_holds ready)).unlimited.mono fun w ⟨held, kept⟩ => ?_
  refine ⟨held.pc.trans (by rw [last_pc]), held.segment, Wide.changes_of_frozen kept,
    fun j mem => ?_, ?_⟩
  · have same := List.all_eq_true.mp last_kept j mem
    have at_ := Cell.fits_holds same (held.regs j)
    simp only [keptRegs, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact at_.trans (zero _).symm
    on_goal 4 => exact at_.trans (zero _).symm
    all_goals exact (Eq.trans at_ (zero _).symm).trans (kept_base _)
  · have row : ∀ j < 3, (nth Cells.unknown j
        (five (fun i => nth (.const 0) i news) 0)).Holds setting.table (assignment fs r m b)
          (readLE ((Shape.mk 3 0 20 1 true).view (assignment fs r m b) w.mem)
            (0#64 + BitVec.ofNat 64 (8 * j)) 8) := by
      intro j lt
      rw [BitVec.zero_add]
      exact Cells.fitsRow_holds last_state j
        (held.cells 4 ⟨3, 0, 20, 1, true⟩ rfl j (by simp; omega))
    have words := new_words (fs := fs) ready
    have size : (ShortHash.ripemd160.compress (chaining m (r 0)) b).size = 5 := rfl
    refine Array.ext (by rw [size]; simp [chaining]) fun k lt lt' => ?_
    have small : k < 5 := by simpa [chaining] using lt
    have word := five_holds.mp row k small
    rw [BitVec.zero_add, Shape.read_view (by simp; omega), Shape.start, Nat.zero_add,
      words.den k, getElem!_pos (ShortHash.ripemd160.compress _ _) k lt'] at word
    simp only [chaining, Array.getElem_ofFn]
    refine (congrArg UInt32.ofBitVec (Eq.trans ?_ word))
    exact congrArg (fun a => (readLE w.mem (a + BitVec.ofNat 64 (4 * k)) 4).truncate 32)
      (BitVec.add_zero _).symm

end BtcLean.Impl.ISA.X86.GoRipemd160
