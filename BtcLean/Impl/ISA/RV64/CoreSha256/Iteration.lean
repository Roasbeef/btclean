import BtcLean.Impl.ISA.RV64.CoreSha256.StageLayout
import BtcLean.Impl.ISA.RV64.Reflect.Return

/-!
  # One block of Core's SHA-256 block function

  Checked claims:

  * one pass through the loop computes the compression function for the next
    block of the message
  * after the last block, the loop ends
-/

namespace BtcLean.Impl.ISA.RV64.CoreSha256

open BtcLean.Impl.Btcd.RiscV (Word State readLE DisjointRead)
open BtcLean.Impl.ISA.Reflect
open BtcLean.Impl.ISA.RV64.Reflect
open BtcLean.Impl.ISA.Core.Sha (chaining progress block)

variable {p : Permissions} {lib : Library} {u v : State} {cell guard : Word} {A : Assignment}
  {i : Nat}

/-- The names of the message words have the values of a block. -/
def HasBlock (u : State) (i : Nat) (A : Assignment) : Prop :=
  ∀ k < 16, A.free (9 + k) = (block (messageWords u) i)[k]!.toBitVec

/-- Only the bytes that the call can change differ. -/
def Kept (p : Permissions) (u v : State) : Prop :=
  ∀ x, ¬(p.limit (Changed u)).writable x → v.mem x = u.mem x

/-- The state at the head of the loop before block `i`. -/
def AtHead (p : Permissions) (u : State) (cell guard : Word) (i : Nat) (v : State) : Prop :=
  Kept p u v ∧ ∃ A, Stage u cell guard i i A ∧ HasBlock u i A ∧
    loop.Holds setting.table A setting.shapes v

/-- The state after the last block. -/
def AtEnd (p : Permissions) (u : State) (cell guard : Word) (v : State) : Prop :=
  Kept p u v ∧ ∃ A, Stage u cell guard ((u.regs 12).toNat - 1) (u.regs 12).toNat A ∧
    leave.Holds setting.table A setting.shapes v

/-- The checked run applies to each block. -/
theorem Stage.fits {done : Nat} (stage : Stage u cell guard i done A)
    (call : TransformCall p u cell guard) (rev : ∀ q, Reverses q lib reverseEntry)
    (lt : i < (u.regs 12).toNat) (kept : Kept p u v) :
    setting.Fits A (p.limit (Changed u)) lib v where
  ready := table_ready
  layout := stage.layout call lt
  loaded := ⟨fun j inside => (kept _ ((p.limit _).protectedCode _
    (call.loaded.executable.2 j inside))).trans (call.loaded.mapped j inside),
    call.loaded.executable⟩
  reverses := rev _

/-- The chaining words for the next block. -/
private theorem next_words (stage : Stage u cell guard i i A) (has : HasBlock u i A) :
    Words setting.table A (stateAfter u (i + 1)) news := by
  rw [stateAfter, Core.Sha.progress_succ]
  refine Reflect.Sha256.compress_run table_ready ?_ ?_ news_eq
  · refine names_words table_opens (by decide) (by decide) (by decide) ?_ stage.words
    exact Core.Sha.progress_size (by simp [chaining]) i
  · exact names_words table_opens (by decide) (by decide) (by decide)
      (Core.Sha.block_size _ _) has

private theorem nth_out : ∀ {l : List Nat} {i : Nat}, l.length ≤ i → nth 0 i l = 0
  | [], i, _ => by cases i <;> rfl
  | _ :: l, i + 1, h => nth_out (l := l) (by simpa using h)

/-- The stage after a block. -/
private theorem next_stage (stage : Stage u cell guard i i A) (has : HasBlock u i A)
    {shift : List Nat} (short : shift.length ≤ 100) {j : Nat} (fresh : Nat → BitVec 32)
    (zero : nth 0 1 shift = 0 ∧ nth 0 2 shift = 0 ∧ nth 0 5 shift = 0 ∧ nth 0 6 shift = 0)
    (chunk : u.regs 11 + BitVec.ofNat 64 (64 * i) + BitVec.ofNat 64 (nth 0 3 shift) =
      u.regs 11 + BitVec.ofNat 64 (64 * j))
    (left : u.regs 12 - BitVec.ofNat 64 i + BitVec.ofNat 64 (nth 0 4 shift) =
      u.regs 12 - BitVec.ofNat 64 j) :
    Stage u cell guard j (i + 1) (A.renew setting.table shift news fresh) := by
  have base (b : Nat) : (A.renew setting.table shift news fresh).base (b + 1) =
    A.base (b + 1) + BitVec.ofNat 64 (nth 0 (b + 1) shift) := rfl
  have same (b : Nat) (h : nth 0 (b + 1) shift = 0) :
      (A.renew setting.table shift news fresh).base (b + 1) = A.base (b + 1) := by
    rw [base, h]
    exact BitVec.add_zero _
  refine ⟨(same 0 zero.1).trans stage.low, (same 1 zero.2.1).trans stage.state, ?_, ?_,
    (same 4 zero.2.2.1).trans stage.cell, (same 5 zero.2.2.2).trans stage.guard,
    fun k lt => ?_, fun k lt => ?_⟩
  · rw [base 2, stage.chunk, chunk]
  · rw [base 3, stage.left, left]
  · rw [show 100 + k = (99 + k) + 1 by omega, same _ (nth_out (by omega)), ← stage.kept k lt]
    congr 1
    omega
  · have den := (next_words stage has).den k
    have length : news.length = 8 := by decide +kernel
    change ite _ _ _ = _
    rw [ite_eq_left ⟨by omega, by omega⟩, show 1 + k - 1 = k by omega, den]

private theorem reverse_twice (x : BitVec 32) : reverse (reverse x) = x := by
  unfold reverse
  bv_decide

/-- The message has the words of a block in memory. -/
theorem block_memory (call : TransformCall p u cell guard) (kept : Kept p u v)
    (lt : i < (u.regs 12).toNat) {k : Nat} (small : k < 16) :
    (readLE v.mem (u.regs 11 + BitVec.ofNat 64 (64 * i) + BitVec.ofNat 64 (4 * k)) 4).truncate 32 =
      reverse ((block (messageWords u) i)[k]!.toBitVec) := by
  rw [messageWords, Core.Sha.message_word _ _ _ small (by rw [message_size call]; omega),
    reverse_twice, BitVec.add_assoc, ← BitVec.ofNat_add]
  have low := call.frameApart (u.regs 11, 64 * (u.regs 12).toNat) (by simp)
  have high := call.stateApart (u.regs 11, 64 * (u.regs 12).toNat) (by simp)
  rw [kept_read kept (part_apart low (by omega)) (part_apart high (by omega))]

private theorem last_test (x : Word) {i : Nat} (lt : i < x.toNat) :
    (x - BitVec.ofNat 64 i + 0xfffffffffffffffe == 0xffffffffffffffff) =
      decide (i + 1 = x.toNat) := by
  have size := x.isLt
  have same : (x - BitVec.ofNat 64 i + 0xfffffffffffffffe == 0xffffffffffffffff) =
      (BitVec.ofNat 64 i + 1 == x) := by
    generalize BitVec.ofNat 64 i = y
    bv_decide
  rw [same, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj, BitVec.toNat_add,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64)]
  change (i + 1) % 2 ^ 64 = _ ↔ _
  rw [Nat.mod_eq_of_lt (by omega : i + 1 < 2 ^ 64)]

/-- One pass through the loop. -/
theorem iteration (call : TransformCall p u cell guard) (rev : ∀ q, Reverses q lib reverseEntry)
    (lt : i < (u.regs 12).toNat) (head : AtHead p u cell guard i v) :
    Served (p.limit (Changed u)) lib (fun w =>
      if i + 1 = (u.regs 12).toNat then AtEnd p u cell guard w
      else AtHead p u cell guard (i + 1) w) v := by
  obtain ⟨kept, A, stage, has, held⟩ := head
  refine (last.leads A _ lib v (stage.fits call rev lt kept) held).bind fun w ⟨done, frame⟩ => ?_
  have kept' : Kept p u w := fun x out => (frame x out).trans (kept x out)
  have fits := stage.fits (lib := lib) call rev lt kept'
  have count : w.regs 15 = u.regs 12 - BitVec.ofNat 64 i + BitVec.ofNat 64 0xfffffffffffffffe := by
    have := Value.fits_holds last_count (done.regs 15)
    rw [← stage.left]
    exact this
  have ones : w.regs 11 = BitVec.ofNat 64 0xffffffffffffffff :=
    Value.constant_holds rfl (Value.fits_holds last_ones (done.regs 11))
  have test : (w.regs 15 == w.regs 11) = decide (i + 1 = (u.regs 12).toNat) := by
    rw [count, ones]
    exact last_test _ lt
  by_cases final : i + 1 = (u.regs 12).toNat
  · simp only [final, ite_true]
    refine (Setting.branch (taken := true) fits done state_pcs.2.1 fetch_loop (by decide)
      (congrArg some (test.trans (decide_eq_true final)))).mono fun x ⟨at_, frame'⟩ => ?_
    refine ⟨fun y out => (frame' y out).trans (kept' y out), _, ?_, Setting.renews_holds
      (fresh := fun _ => 0) last_leave at_.regs at_.cells (fun s _ j _ =>
        Cells.fitsRow_holds leave_block j (by cases j <;> trivial))
      (at_.pc.trans (by rw [targets.2.1]))⟩
    rw [← final, Nat.add_sub_cancel]
    exact next_stage stage has (by simp) _ ⟨rfl, rfl, rfl, rfl⟩ (BitVec.add_zero _)
      (BitVec.add_zero _)
  · simp only [final, ite_false]
    refine (Setting.branch_to (taken := false) fits done state_pcs.2.1 fetch_loop (by decide)
      (congrArg some (test.trans (decide_eq_false final))) targets.2.2.1 last_back).bind
      fun x ⟨at_, frame'⟩ => ?_
    have kept'' : Kept p u x := fun y out => (frame' y out).trans (kept' y out)
    refine (again.leads A _ lib x (stage.fits call rev lt kept'') at_).mono
      fun y ⟨back, frame''⟩ => ?_
    have kept3 : Kept p u y := fun z out => (frame'' z out).trans (kept'' z out)
    have next : Stage u cell guard (i + 1) (i + 1)
        (A.renew setting.table [0, 0, 0, 64, 0xffffffffffffffff] news
          fun k => (block (messageWords u) (i + 1))[k - 9]!.toBitVec) := by
      refine next_stage stage has (by simp) _ ⟨rfl, rfl, rfl, rfl⟩ ?_ ?_
      · change _ + BitVec.ofNat 64 64 = _
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        congr 2
      · change _ + BitVec.ofNat 64 0xffffffffffffffff = _
        rw [BitVec.ofNat_add]
        generalize u.regs 12 = x
        generalize BitVec.ofNat 64 i = y
        bv_decide
    have has' : HasBlock u (i + 1) (A.renew setting.table [0, 0, 0, 64, 0xffffffffffffffff] news
        fun k => (block (messageWords u) (i + 1))[k - 9]!.toBitVec) := by
      intro k small
      change ite _ _ _ = _
      rw [news_length, ite_eq_right (by omega), Nat.add_sub_cancel_left]
    refine ⟨kept3, _, next, has', Setting.renews_holds again_loop back.regs back.cells
      (fun s at2 j inside => ?_) (back.pc.trans (by rw [again_pc]))⟩
    obtain rfl : Shape.mk 3 0 64 1 false = s := by simpa [setting, transformShapes] using at2
    rw [Shape.read_view (by simp at inside ⊢; omega), Shape.start, next.chunk]
    refine Cells.fitsRow_holds loop_block j ?_
    refine (pairs_holds (f := .reversed) (first := 9) (count := 8)).mpr (fun k small => ?_) j
      (by simp at inside; omega)
    rw [den_reversed_name table_opens (by decide) (by omega) (by omega), has' k (by omega),
      ← block_memory call kept3 (by omega) (by omega), BitVec.add_zero]

end BtcLean.Impl.ISA.RV64.CoreSha256
