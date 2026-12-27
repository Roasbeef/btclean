import BtcLean.Impl.ISA.Core.ShortHashWords
import BtcLean.Impl.ISA.RV64.CoreShortHash.BlockRun
import BtcLean.Impl.ISA.RV64.Limit

/-!
  # A call of a block function of SHA-1 or RIPEMD-160 on RV64

  A0 points to the chaining words and A1 to the block.

  Checked claims:

  * the memory ranges of the checked run have their places and permissions
  * the machine state at the call fits the start of the checked run
-/

namespace BtcLean.Impl.ISA.RV64.CoreShortHash

open BtcLean.Impl.Btcd.RiscV (Word State Memory readLE DisjointRead)
open BtcLean.Impl.ISA.Core (ShortHash)
open BtcLean.Impl.ISA.Core.ShortHash (chaining chaining_get block block_word order_order)
open BtcLean.Impl.ISA.Core.Sha (slice)
open BtcLean.Impl.ISA.Reflect
open BtcLean.Impl.ISA.RV64.Reflect

variable {h : ShortHash} {run : BlockRun h} {p : Permissions} {lib : Library} {u v : State}
  {cell : Word}

/-- The bytes that a block function with a frame of `n` bytes can change. -/
def Changed (n : Nat) (u : State) (x : Word) : Prop :=
  (x - (u.regs 2 - BitVec.ofNat 64 n)).toNat < n ∨ (x - u.regs 10).toNat < 20

/-- What the caller of a block function establishes. -/
structure BlockCall (run : BlockRun h) (p : Permissions) (u : State) (cell : Word) : Prop where
  /-- Control has reached the entry. -/
  pc : u.pc = BitVec.ofNat 64 run.code.base
  /-- The code is loaded. -/
  loaded : run.code.Loaded p u.mem
  /-- The return address is an instruction address. -/
  link : (u.regs 1).toNat % 2 = 0
  /-- The stack pointer is a multiple of 8. -/
  top : (u.regs 2).toNat % 8 = 0
  /-- The function may use its frame below the stack pointer. -/
  frame : Span p.readable (u.regs 2 - BitVec.ofNat 64 run.frame) run.frame ∧
    Span p.writable (u.regs 2 - BitVec.ofNat 64 run.frame) run.frame
  /-- The chaining words are aligned. -/
  aligned : (u.regs 10).toNat % 8 = 0
  /-- The chaining words may be read and written. -/
  state : Span p.readable (u.regs 10) 20 ∧ Span p.writable (u.regs 10) 20
  /-- The block may be read. -/
  chunk : Span p.readable (u.regs 11) 64
  /-- The table of global offsets has the address of the stack guard. -/
  slot : DataAccess p.readable 0xd04a98 8 ∧ readLE u.mem 0xd04a98 8 = cell
  /-- The stack guard may be read. -/
  guard : DataAccess p.readable cell 8
  /-- The frame does not overlap the other ranges. -/
  frameApart : ∀ r ∈ [(u.regs 10, 20), (u.regs 11, 64), (0xd04a98, 8), (cell, 8)],
    DisjointRead (u.regs 2 - BitVec.ofNat 64 run.frame) run.frame r.1 r.2
  /-- The chaining words do not overlap the other ranges. -/
  stateApart : ∀ r ∈ [(u.regs 2 - BitVec.ofNat 64 run.frame, run.frame), (u.regs 11, 64),
    (0xd04a98, 8), (cell, 8)], DisjointRead (u.regs 10) 20 r.1 r.2

/-- The words and addresses at the entry. -/
def entryAssignment (h : ShortHash) (n : Nat) (u : State) (cell : Word) : Assignment where
  free k := if k ≤ 5 then (chaining u.mem (u.regs 10))[k - 1]!.toBitVec
    else (block (h.words (slice u.mem (u.regs 11) 64)) 0)[k - 6]!.toBitVec
  base b := match b with
    | 0 => 0
    | 1 => u.regs 2 - BitVec.ofNat 64 n
    | 2 => u.regs 10
    | 3 => u.regs 11
    | 4 => u.regs 12
    | 5 => cell
    | 6 => readLE u.mem cell 8
    | b => u.regs (b - 100)
  origin := rfl

/-- The registers of the caller. -/
theorem entry_kept (h : ShortHash) (n : Nat) (u : State) (cell : Word) (j : Nat) :
    (entryAssignment h n u cell).base (100 + j) = u.regs j := by
  rw [show 100 + j = 93 + j + 7 by omega]
  change u.regs (93 + j + 7 - 100) = _
  congr 1
  omega

private theorem inside_span {a : Word} {n : Nat} (small : n < 2 ^ 64) :
    ∀ j < n, (a + BitVec.ofNat 64 j - a).toNat < n := by
  intro j lt
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact lt

private theorem start_zero (a : Word) : a + BitVec.ofNat 64 0 = a := BitVec.add_zero a

/-- The ranges have their places and permissions. -/
theorem BlockCall.layout (call : BlockCall run p u cell) :
    Layout (entryAssignment h run.frame u cell) (p.limit (Changed run.frame u))
      (blockShapes run.frame) := by
  obtain ⟨whole, small⟩ := run.frameSize
  have frame : (Shape.mk 1 0 run.frame 8 true).start (entryAssignment h run.frame u cell) =
      u.regs 2 - BitVec.ofNat 64 run.frame := start_zero _
  have state : (Shape.mk 2 0 20 8 true).start (entryAssignment h run.frame u cell) =
      u.regs 10 := start_zero _
  have chunk : (Shape.mk 3 0 64 1 false).start (entryAssignment h run.frame u cell) =
      u.regs 11 := start_zero _
  have slot : (Shape.mk 0 0xd04a98 8 8 false).start (entryAssignment h run.frame u cell) =
      0xd04a98 := BitVec.zero_add _
  have guards : (Shape.mk 5 0 8 8 false).start (entryAssignment h run.frame u cell) = cell :=
    start_zero _
  constructor
  · intro j s at_
    match j, at_ with
    | 0, at_ =>
      cases at_
      refine ⟨by rw [frame]; exact call.frame.1, fun _ => ?_, ?_⟩
      · rw [frame]
        exact ⟨call.frame.2.1, fun j lt => ⟨call.frame.2.2 j lt,
          .inl (inside_span (Nat.lt_of_le_of_lt small (by decide)) j lt)⟩⟩
      · rw [frame]
        have top := call.top
        dsimp only
        rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
        omega
    | 1, at_ =>
      cases at_
      refine ⟨by rw [state]; exact call.state.1, fun _ => ?_, by rw [state]; exact call.aligned⟩
      rw [state]
      exact ⟨call.state.2.1, fun j lt => ⟨call.state.2.2 j lt,
        .inr (inside_span (by decide) j lt)⟩⟩
    | 2, at_ =>
      cases at_
      exact ⟨by rw [chunk]; exact call.chunk, (fun h => nomatch h), Nat.mod_one _⟩
    | 3, at_ =>
      cases at_
      exact ⟨by rw [slot]; exact call.slot.1.2, (fun h => nomatch h), by rw [slot]; rfl⟩
    | 4, at_ =>
      cases at_
      exact ⟨by rw [guards]; exact call.guard.2, (fun h => nomatch h),
        by rw [guards]; exact call.guard.1⟩
    | j + 5, at_ => simp [blockShapes] at at_
  · intro j k s r at_ at' ne writable
    have low := call.frameApart
    have high := call.stateApart
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true] at low high
    match j, at_ with
    | 0, at_ =>
      cases at_
      rw [frame]
      match k, at' with
      | 0, _ => exact absurd rfl ne
      | 1, at' => cases at'; rw [state]; exact low.1
      | 2, at' => cases at'; rw [chunk]; exact low.2.1
      | 3, at' => cases at'; rw [slot]; exact low.2.2.1
      | 4, at' => cases at'; rw [guards]; exact low.2.2.2
      | k + 5, at' => simp [blockShapes] at at'
    | 1, at_ =>
      cases at_
      rw [state]
      match k, at' with
      | 0, at' => cases at'; rw [frame]; exact high.1
      | 1, _ => exact absurd rfl ne
      | 2, at' => cases at'; rw [chunk]; exact high.2.1
      | 3, at' => cases at'; rw [slot]; exact high.2.2.1
      | 4, at' => cases at'; rw [guards]; exact high.2.2.2
      | k + 5, at' => simp [blockShapes] at at'
    | 2, at_ | 3, at_ | 4, at_ =>
      cases at_
      contradiction
    | j + 5, at_ => simp [blockShapes] at at_

/-- The checked run applies after changes of the writable bytes. -/
theorem BlockCall.fits (call : BlockCall run p u cell) (rev : ∀ q, Reverses q lib reverseEntry)
    (kept : ∀ x, ¬(p.limit (Changed run.frame u)).writable x → v.mem x = u.mem x) :
    (blockSetting run.table run.code run.frame).Fits (entryAssignment h run.frame u cell)
      (p.limit (Changed run.frame u)) lib v where
  ready := run.ready
  layout := call.layout
  loaded := ⟨fun j inside => (kept _ ((p.limit _).protectedCode _
    (call.loaded.executable.2 j inside))).trans (call.loaded.mapped j inside),
    call.loaded.executable⟩
  reverses := rev _

private theorem unknown_row (n j : Nat) :
    nth Cells.unknown j (List.replicate n (.whole .top)) = Cells.unknown := by
  induction n generalizing j with
  | zero => cases j <;> rfl
  | succ n ih =>
    cases j with
    | zero => rfl
    | succ j => exact ih j

private theorem load_den {t : Table} {A : Assignment} {k : Nat} (opens : t.opens 21 = true)
    (pos : 0 < k) (le : k ≤ 21) : A.den t (loadExpr h k) = h.order (A.free k) := by
  cases h
  · exact den_name opens (by decide) pos le
  · exact den_reversed_name opens (by decide) pos le

/-- The state at the entry fits its description. -/
theorem BlockCall.holds (call : BlockCall run p u cell) :
    (blockStart h run.code.base run.frame).Holds run.table (entryAssignment h run.frame u cell)
      (blockShapes run.frame) u := by
  refine ⟨call.pc, fun i => ?_, fun i s at_ j inside => ?_⟩
  · cases i with
    | zero => exact (BitVec.add_zero (0 : Word)).symm
    | succ i =>
      change (nth .top (i + 1) (blockStart h run.code.base run.frame).regs).Holds _ _
        (u.regs (i + 1))
      by_cases lt : i + 1 < 32
      · rw [blockStart, nth_map _ _ (x := i + 1) (by simp [lt])]
        generalize eq : i + 1 = k at lt
        match k with
        | 0 => omega
        | 2 => exact (BitVec.sub_add_cancel _ _).symm
        | 10 | 11 => exact (BitVec.add_zero _).symm
        | 1 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | k + 12 =>
          exact ((BitVec.add_zero _).trans (entry_kept h run.frame u cell _)).symm
      · rw [length_nth _ (by simpa [blockStart] using lt)]
        trivial
  · match i, at_ with
    | 0, at_ =>
      change (nth _ j (List.replicate _ (Cell.whole .top))).Holds _ _ _
      rw [unknown_row]
      trivial
    | 1, at_ =>
      obtain rfl : Shape.mk 2 0 20 8 true = s := by simpa [blockShapes] using at_
      have row := (five_holds (t := run.table) (A := entryAssignment h run.frame u cell)
        (m := (Shape.mk 2 0 20 8 true).view (entryAssignment h run.frame u cell) u.mem) (a := 0#64)
        (f := .name) (first := 1)).mpr (fun k small => ?_) j (by simp at inside; omega)
      · rwa [BitVec.zero_add] at row
      rw [BitVec.zero_add, Shape.read_view (by simp; omega), Shape.start,
        den_name run.opens (by decide) (by omega) (by omega)]
      change _ = ite _ _ _
      rw [ite_eq_left (by omega), Nat.add_sub_cancel_left, chaining_get _ _ small]
      exact congrArg (fun a => (readLE u.mem (a + BitVec.ofNat 64 (4 * k)) 4).truncate 32)
        (start_zero _)
    | 2, at_ =>
      obtain rfl : Shape.mk 3 0 64 1 false = s := by simpa [blockShapes] using at_
      rw [Shape.read_view (by simp at inside ⊢; omega)]
      refine (pairs_holds (f := loadExpr h) (first := 6) (count := 8)).mpr (fun k small => ?_) j
        (by simp at inside; omega)
      rw [Shape.start, load_den run.opens (by omega) (by omega)]
      change _ = h.order (ite _ _ _)
      rw [ite_eq_right (by omega), Nat.add_sub_cancel_left, block_word h _ _ (by omega),
        order_order]
      exact congrArg (fun a => (readLE u.mem (a + BitVec.ofNat 64 (4 * k)) 4).truncate 32)
        (start_zero _)
    | 3, at_ =>
      obtain rfl : Shape.mk 0 0xd04a98 8 8 false = s := by simpa [blockShapes] using at_
      obtain rfl : j = 0 := by simp at inside; omega
      rw [Shape.read_view (by simp)]
      refine Eq.trans ?_ (call.slot.2.trans (BitVec.add_zero _).symm)
      exact congrArg (readLE u.mem · 8) ((start_zero _).trans (BitVec.zero_add _))
    | 4, at_ =>
      obtain rfl : Shape.mk 5 0 8 8 false = s := by simpa [blockShapes] using at_
      obtain rfl : j = 0 := by simp at inside; omega
      rw [Shape.read_view (by simp)]
      refine Eq.trans ?_ (BitVec.add_zero _).symm
      exact congrArg (readLE u.mem · 8) ((start_zero _).trans (start_zero _))
    | i + 5, at_ => simp [blockShapes] at at_

end BtcLean.Impl.ISA.RV64.CoreShortHash
