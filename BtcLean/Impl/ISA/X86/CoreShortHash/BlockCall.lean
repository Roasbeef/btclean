import BtcLean.Impl.ISA.Core.ShortHashWords
import BtcLean.Impl.ISA.X86.CoreShortHash.BlockRun
import BtcLean.Impl.ISA.X86.Reflect.Pairs
import BtcLean.Impl.ISA.X86.Reflect.Return

/-!
  # A call of a block function of SHA-1 or RIPEMD-160 on x86-64

  RDI points to the chaining words and RSI to the block.

  Checked claims:

  * the memory ranges of the checked run have their places and permissions
  * the machine state at the call fits the start of the checked run
-/

namespace BtcLean.Impl.ISA.X86.CoreShortHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.Core (ShortHash)
open BtcLean.Impl.ISA.Core.ShortHash (chaining chaining_get block block_word order_order)
open BtcLean.Impl.ISA.Core.Sha (slice)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Reflect
open BtcLean.Impl.ISA.X86.Reflect
open Wide (reads writes user Canonical Forward Within)

variable {h : ShortHash} {run : BlockRun h} {p : Permissions} {u v : State}

/-- The ranges that a block function can change: its frame and the chaining words. -/
def blockWrites (u : State) : List (Word × Nat) := [(u.regs 4 - 152, 152), (u.regs 7, 20)]

/-- What the caller of a block function establishes. -/
structure BlockCall (run : BlockRun h) (p : Permissions) (u : State) : Prop where
  /-- Control has reached the entry. -/
  pc : u.pc = BitVec.ofNat 64 run.code.base
  /-- The code is loaded. -/
  loaded : run.code.Loaded (user p) u.mem
  /-- The return address is on the stack. -/
  back : Span (reads p) (u.regs 4) 8 ∧ Canonical (readLE u.mem (u.regs 4) 8)
  /-- The direction flag is clear. -/
  forward : Forward u.regs
  /-- The function may use 152 bytes below the return address. -/
  frame : Span (reads p) (u.regs 4 - 152) 152 ∧ Span (writes p) (u.regs 4 - 152) 152
  /-- The chaining words may be read and written. -/
  state : Span (reads p) (u.regs 7) 20 ∧ Span (writes p) (u.regs 7) 20
  /-- The block may be read. -/
  chunk : Span (reads p) (u.regs 6) 64
  /-- The stack guard may be read. -/
  guard : Span (reads p) (u.fsBase + 0x28) 8
  /-- The frame does not overlap the other ranges. -/
  frameApart : ∀ r ∈ [(u.regs 7, 20), (u.regs 6, 64), (u.fsBase + 0x28, 8)],
    DisjointRead (u.regs 4 - 152) 152 r.1 r.2
  /-- The chaining words do not overlap the other ranges. -/
  stateApart : ∀ r ∈ [(u.regs 4, 8), (u.regs 6, 64), (u.fsBase + 0x28, 8)],
    DisjointRead (u.regs 7) 20 r.1 r.2

/-- The words and addresses at the entry. -/
def entryAssignment (h : ShortHash) (u : State) : Assignment where
  free k := if k ≤ 5 then (chaining u.mem (u.regs 7))[k - 1]!.toBitVec
    else (block (h.words (slice u.mem (u.regs 6) 64)) 0)[k - 6]!.toBitVec
  base b := match b with
    | 0 => 0
    | 1 => u.fsBase
    | 2 => u.regs 4 - 152
    | 3 => u.regs 7
    | 4 => u.regs 6
    | 5 => readLE u.mem (u.fsBase + 0x28) 8
    | 6 => readLE u.mem (u.regs 4) 8
    | b => u.regs (b - 100)
  origin := rfl

/-- The registers of the caller. -/
theorem entry_kept (h : ShortHash) (u : State) (j : Nat) :
    (entryAssignment h u).base (100 + j) = u.regs j := by
  rw [show 100 + j = 93 + j + 7 by omega]
  change u.regs (93 + j + 7 - 100) = _
  congr 1
  omega

private theorem start_zero (a : Word) : a + BitVec.ofNat 64 0 = a := BitVec.add_zero a

private theorem start_link (a : Word) : a - 152 + BitVec.ofNat 64 152 = a :=
  BitVec.sub_add_cancel a 152

private theorem frame_link (a : Word) : DisjointRead (a - 152) 152 a 8 := by
  intro j lt
  rw [show a + BitVec.ofNat 64 j - (a - 152) = BitVec.ofNat 64 (152 + j) by
    rw [BitVec.ofNat_add]
    generalize BitVec.ofNat 64 j = b
    bv_decide, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

/-- The return address and the block are not among the changed ranges. -/
theorem BlockCall.clear (call : BlockCall run p u) :
    Clear (blockWrites u) (u.regs 4) 8 := by
  intro r mem
  simp only [blockWrites, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact frame_link _
  · exact call.stateApart _ (.head _)

/-- The ranges have their places and permissions. -/
theorem BlockCall.layout (call : BlockCall run p u) :
    Layout (entryAssignment h u) (user (p.limit (Within (blockWrites u)))) blockShapes := by
  have low := call.frameApart
  have high := call.stateApart
  have both := (low _ (.head _)).flip
  have link := frame_link (u.regs 4)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true] at low high
  have frame : (Shape.mk 2 0 152 1 true).start (entryAssignment h u) = u.regs 4 - 152 :=
    start_zero _
  have back : (Shape.mk 2 152 8 1 false).start (entryAssignment h u) = u.regs 4 := start_link _
  have state : (Shape.mk 3 0 20 1 true).start (entryAssignment h u) = u.regs 7 := start_zero _
  have chunk : (Shape.mk 4 0 64 1 false).start (entryAssignment h u) = u.regs 6 := start_zero _
  have guards : (Shape.mk 1 0x28 8 1 false).start (entryAssignment h u) = u.fsBase + 0x28 := rfl
  have one : (u.regs 4 - 152, 152) ∈ blockWrites u := .head _
  have two : (u.regs 7, 20) ∈ blockWrites u := .tail _ (.head _)
  apply layout_within
  · simp only [blockShapes, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true, frame, back, state, chunk, guards, one, two, true_and, true_implies,
      Bool.false_eq_true]
    exact ⟨call.frame, call.back.1, call.state, call.chunk, call.guard⟩
  · simp only [blockShapes, List.pairwise_cons, List.forall_mem_cons, List.not_mem_nil,
      false_implies, implies_true, and_true, Separate, frame, back, state, chunk, guards,
      Bool.or_true, Bool.or_false, Bool.true_or, Bool.false_eq_true, true_implies,
      List.Pairwise.nil]
    exact ⟨⟨link, low⟩, high.1.flip, high.2⟩

private theorem load_den {t : Table} {A : Assignment} {k : Nat} (opens : t.opens 21 = true)
    (pos : 0 < k) (le : k ≤ 21) : A.den t (loadExpr h k) = h.order (A.free k) := by
  cases h
  · exact den_name opens (by decide) pos le
  · exact den_reversed_name opens (by decide) pos le

private theorem unknown_row (n j : Nat) :
    nth Cells.unknown j (List.replicate n (.whole .top)) = Cells.unknown := by
  induction n generalizing j with
  | zero => cases j <;> rfl
  | succ n ih =>
    cases j with
    | zero => rfl
    | succ j => exact ih j

/-- The state at the entry fits its description. -/
theorem BlockCall.holds (call : BlockCall run p u) :
    (blockStart h run.code.base).Holds run.table (entryAssignment h u) blockShapes u := by
  refine ⟨call.pc, fun i => ?_, trivial, fun i s at_ j inside => ?_, rfl⟩
  · change (nth Cells.unknown i (blockStart h run.code.base).regs).Holds _ _ (u.regs i)
    by_cases lt : i < 49
    · rw [blockStart, nth_map _ _ (x := i) (by simp [lt])]
      match i with
      | 4 => exact (start_link _).symm
      | 6 | 7 => exact (BitVec.add_zero _).symm
      | 0 | 1 | 2 | 3 | 5 | i + 8 =>
        exact ((BitVec.add_zero _).trans (entry_kept h u _)).symm
    · rw [length_nth _ (by simpa [blockStart] using lt)]
      trivial
  · match i, at_ with
    | 0, at_ =>
      change (nth _ j (List.replicate _ (Cell.whole .top))).Holds _ _ _
      rw [unknown_row]
      trivial
    | 1, at_ =>
      obtain rfl : Shape.mk 2 152 8 1 false = s := by simpa [blockShapes] using at_
      obtain rfl : j = 0 := by simp at inside; omega
      rw [Shape.read_view (by simp)]
      refine Eq.trans ?_ (BitVec.add_zero _).symm
      exact congrArg (readLE u.mem · 8) ((start_zero _).trans (start_link _))
    | 2, at_ =>
      obtain rfl : Shape.mk 3 0 20 1 true = s := by simpa [blockShapes] using at_
      have row := (five_holds (t := run.table) (A := entryAssignment h u)
        (m := (Shape.mk 3 0 20 1 true).view (entryAssignment h u) u.mem) (a := 0#64)
        (f := .name) (first := 1)).mpr (fun k small => ?_) j (by simp at inside; omega)
      · rwa [BitVec.zero_add] at row
      rw [BitVec.zero_add, Shape.read_view (by simp; omega), Shape.start,
        den_name run.opens (by decide) (by omega) (by omega)]
      change _ = ite _ _ _
      rw [ite_eq_left (by omega), Nat.add_sub_cancel_left, chaining_get _ _ small]
      exact congrArg (fun a => (readLE u.mem (a + BitVec.ofNat 64 (4 * k)) 4).truncate 32)
        (start_zero _)
    | 3, at_ =>
      obtain rfl : Shape.mk 4 0 64 1 false = s := by simpa [blockShapes] using at_
      rw [Shape.read_view (by simp at inside ⊢; omega)]
      refine (pairs_holds (f := loadExpr h) (first := 6) (count := 8)).mpr (fun k small => ?_) j
        (by simp at inside; omega)
      rw [Shape.start, load_den run.opens (by omega) (by omega)]
      change _ = h.order (ite _ _ _)
      rw [ite_eq_right (by omega), Nat.add_sub_cancel_left, block_word h _ _ (by omega),
        order_order]
      exact congrArg (fun a => (readLE u.mem (a + BitVec.ofNat 64 (4 * k)) 4).truncate 32)
        (start_zero _)
    | 4, at_ =>
      obtain rfl : Shape.mk 1 0x28 8 1 false = s := by simpa [blockShapes] using at_
      obtain rfl : j = 0 := by simp at inside; omega
      rw [Shape.read_view (by simp)]
      refine Eq.trans ?_ (BitVec.add_zero _).symm
      exact congrArg (readLE u.mem · 8) (start_zero _)
    | i + 5, at_ => simp [blockShapes] at at_

end BtcLean.Impl.ISA.X86.CoreShortHash
