import BtcLean.Impl.ISA.X86.CoreSha256.StageLayout

/-!
  # One block of Core's SHA-256 block function on x86-64

  Checked claims:

  * one pass through the loop computes the compression function for the next
    block of the message
  * after the last block, the loop ends
-/

namespace BtcLean.Impl.ISA.X86.CoreSha256

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Reflect
open BtcLean.Impl.ISA.X86.Reflect
open BtcLean.Impl.ISA.Core.Sha (chaining progress block)
open Wide (Within)

variable {p : Permissions} {lib : Library} {u v : State} {A : Assignment} {i : Nat} {m : Memory}

/-- The names of the message words have the values of a block. -/
def HasBlock (u : State) (i : Nat) (A : Assignment) : Prop :=
  ∀ k < 16, A.free (9 + k) = (block (messageWords u) i)[k]!.toBitVec

/-- The state at the head of the loop before block `i`. -/
def AtHead (p : Permissions) (u : State) (i : Nat) (v : State) : Prop :=
  Kept p u v.mem ∧ ∃ A, Stage u i i A ∧ HasBlock u i A ∧
    loop.Holds setting.table A setting.shapes v

/-- The state after the last block. -/
def AtEnd (p : Permissions) (u : State) (v : State) : Prop :=
  Kept p u v.mem ∧ ∃ A, Stage u ((u.regs 2).toNat - 1) (u.regs 2).toNat A ∧
    leave.Holds setting.table A setting.shapes v

/-- The chaining words for the next block. -/
private theorem next_words (stage : Stage u i i A) (has : HasBlock u i A) :
    Words setting.table A (stateAfter u (i + 1)) news := by
  rw [stateAfter, Core.Sha.progress_succ]
  refine Sha256.compress_run table_ready ?_ ?_ news_eq
  · refine names_words table_opens (by decide) (by decide) (by decide) ?_ stage.words
    exact Core.Sha.progress_size (by simp [chaining]) i
  · exact names_words table_opens (by decide) (by decide) (by decide)
      (Core.Sha.block_size _ _) has

private theorem nth_out : ∀ {l : List Nat} {i : Nat}, l.length ≤ i → nth 0 i l = 0
  | [], i, _ => by cases i <;> rfl
  | _ :: l, i + 1, h => nth_out (l := l) (by simpa using h)

/-- The stage after a block. -/
private theorem next_stage (stage : Stage u i i A) (has : HasBlock u i A)
    {shift : List Nat} (short : shift.length ≤ 100) {j : Nat} (fresh : Nat → BitVec 32)
    (zero : ∀ b ∈ [1, 2, 3, 6, 7], nth 0 b shift = 0)
    (chunk : u.regs 6 + BitVec.ofNat 64 (64 * i) + BitVec.ofNat 64 (nth 0 4 shift) =
      u.regs 6 + BitVec.ofNat 64 (64 * j))
    (left : u.regs 2 - BitVec.ofNat 64 i + BitVec.ofNat 64 (nth 0 5 shift) =
      u.regs 2 - BitVec.ofNat 64 j) :
    Stage u j (i + 1) (A.renew setting.table shift news fresh) := by
  have base (b : Nat) : (A.renew setting.table shift news fresh).base (b + 1) =
    A.base (b + 1) + BitVec.ofNat 64 (nth 0 (b + 1) shift) := rfl
  have same (b : Nat) (h : nth 0 (b + 1) shift = 0) :
      (A.renew setting.table shift news fresh).base (b + 1) = A.base (b + 1) := by
    rw [base, h]
    exact BitVec.add_zero _
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true] at zero
  obtain ⟨z1, z2, z3, z6, z7⟩ := zero
  refine ⟨(same 0 z1).trans stage.segment, (same 1 z2).trans stage.low,
    (same 2 z3).trans stage.state, ?_, ?_, (same 5 z6).trans stage.guard,
    (same 6 z7).trans stage.link, fun k lt => ?_, fun k lt => ?_⟩
  · rw [base 3, stage.chunk, chunk]
  · rw [base 4, stage.left, left]
  · rw [show 100 + k = (99 + k) + 1 by omega, same _ (nth_out (by omega)), ← stage.kept k lt]
    congr 1
    omega
  · have den := (next_words stage has).den k
    change ite _ _ _ = _
    rw [ite_eq_left ⟨by omega, by rw [news_length]; omega⟩, show 1 + k - 1 = k by omega, den]

private theorem reverse_twice (x : BitVec 32) : reverse (reverse x) = x := by
  unfold reverse
  bv_decide

/-- The message has the words of a block in memory. -/
theorem block_memory (call : TransformCall p u) (kept : Kept p u m)
    (lt : i < (u.regs 2).toNat) {k : Nat} (small : k < 16) :
    (readLE m (u.regs 6 + BitVec.ofNat 64 (64 * i) + BitVec.ofNat 64 (4 * k)) 4).truncate 32 =
      reverse ((block (messageWords u) i)[k]!.toBitVec) := by
  rw [messageWords, Core.Sha.message_word _ _ _ small (by rw [message_size call]; omega),
    reverse_twice, BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [(Wide.changes_of_frozen kept).read (call.clearChunk.field _ _ (by omega))]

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

private theorem unequal (x y : Word) : (Wide.minus x y).test 5 = some !(x == y) := by
  change some (!(x - y - BitVec.ofNat 64 0 == 0)) = _
  congr 2
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl]
  bv_decide

private theorem one_less (x y : Word) :
    x - y + BitVec.ofNat 64 0xffffffffffffffff = x - (y + BitVec.ofNat 64 1) := by
  bv_decide

/-- One pass through the loop. -/
theorem iteration (call : TransformCall p u) (lt : i < (u.regs 2).toNat) (head : AtHead p u i v) :
    Wide.Leads (p.limit (Within (transformWrites u))) lib v fun w =>
      if i + 1 = (u.regs 2).toNat then AtEnd p u w else AtHead p u (i + 1) w := by
  obtain ⟨kept, A, stage, has, held⟩ := head
  refine (last.leads A _ lib v (stage.fits call lt kept) held).bind fun w ⟨done, frame⟩ => ?_
  have kept' : Kept p u w.mem := kept.trans frame
  have fits := stage.fits call lt kept'
  have count : w.regs 0 = u.regs 2 - BitVec.ofNat 64 i + 0xfffffffffffffffe := by
    rw [← stage.left]
    exact Cell.fits_holds last_count (done.regs 0)
  have test : (w.regs 0 == 0xffffffffffffffff) = decide (i + 1 = (u.regs 2).toNat) := by
    rw [count]
    exact last_test _ lt
  have low : last.pc + 4 < 2 ^ 47 ∧ leave.pc < 2 ^ 47 ∧ loop.pc < 2 ^ 47 := by decide +kernel
  have code (c : Bool) (eq : (w.regs 0 == 0xffffffffffffffff) = c) :
      (Wide.minus (w.regs 0) 0xffffffffffffffff).test 5 = some !c := eq ▸ unequal _ _
  have run : Wide.execute (.alu .cmp 64 (.reg 0) (.imm 0xffffffffffffffff)) 4 w =
      some { w with
        pc := w.pc + BitVec.ofNat 64 4
        flags := Wide.minus (w.regs 0) 0xffffffffffffffff } := by
    change some _ = some _
    congr 3
  by_cases final : i + 1 = (u.regs 2).toNat
  · simp only [final, ite_true]
    refine (Setting.branch (next := { last with pc := leave.pc, flags := .none }) fits done
      fetch_compare ⟨trivial, trivial⟩ run fetch_again
      (code true (test.trans (decide_eq_true final))) ⟨low.1, low.2.1⟩ targets.2.1
      last_same rfl).mono fun x ⟨at_, mem⟩ => ?_
    refine ⟨mem ▸ kept', _, ?_, Setting.renews_holds (fresh := fun _ => 0) last_leave at_.regs
      at_.cells at_.segment (fun s _ j _ => Cells.fitsRow_holds leave_block j
        (by cases j <;> trivial)) at_.pc⟩
    rw [← final, Nat.add_sub_cancel]
    exact next_stage stage has (by simp) _ (by decide) (BitVec.add_zero _) (BitVec.add_zero _)
  · simp only [final, ite_false]
    refine (Setting.branch (next := { last with pc := loop.pc, flags := .none }) fits done
      fetch_compare ⟨trivial, trivial⟩ run fetch_again
      (code false (test.trans (decide_eq_false final))) ⟨low.1, low.2.2⟩ targets.2.2.1
      last_same rfl).mono fun x ⟨at_, mem⟩ => ?_
    let fresh := fun k => (block (messageWords u) (i + 1))[k - 9]!.toBitVec
    have next : Stage u (i + 1) (i + 1)
        (A.renew setting.table [0, 0, 0, 0, 64, 0xffffffffffffffff] news fresh) := by
      refine next_stage stage has (by simp) _ (by decide) ?_ ?_
      · change _ + BitVec.ofNat 64 64 = _
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        congr 2
      · change _ + BitVec.ofNat 64 0xffffffffffffffff = _
        rw [BitVec.ofNat_add]
        exact one_less _ _
    have has' : HasBlock u (i + 1)
        (A.renew setting.table [0, 0, 0, 0, 64, 0xffffffffffffffff] news fresh) := by
      intro k small
      change ite _ _ _ = _
      rw [news_length, ite_eq_right (by omega), Nat.add_sub_cancel_left]
    have kept3 : Kept p u x.mem := mem ▸ kept'
    refine ⟨kept3, _, next, has', Setting.renews_holds (fresh := fresh) last_loop at_.regs
      at_.cells at_.segment ?_ at_.pc⟩
    intro s at2 j inside
    obtain rfl : Shape.mk 4 0 64 1 false = s := by simpa [setting, transformShapes] using at2
    have bound : 8 * j + 8 ≤ 64 := by
      have : 8 * j < 64 := inside
      omega
    rw [Shape.read_view (s := ⟨4, 0, 64, 1, false⟩) bound, Shape.start, next.chunk]
    refine Cells.fitsRow_holds loop_block j ?_
    refine (pairs_holds (f := .reversed) (first := 9) (count := 8)).mpr (fun k small => ?_) j
      (by omega)
    rw [den_reversed_name table_opens (by decide) (by omega) (by omega), has' k (by omega),
      ← block_memory call kept3 (by omega) (by omega), BitVec.add_zero]

end BtcLean.Impl.ISA.X86.CoreSha256
