import BtcLean.Impl.ISA.Changes
import BtcLean.Impl.ISA.RV64.GoSha256.BlockStage
import BtcLean.Impl.ISA.RV64.WideBlock
import BtcLean.Impl.ISA.Reflect.Words

/-!
  # The loop of btcd's SHA-256 block function on RV64

  Checked claims:

  * one pass through the loop computes the compression function for the next
    block of the message
  * after the last block, the loop ends with the chaining words of the whole
    message
  * the loop only writes to the chaining words and to its frame
-/

namespace BtcLean.Impl.ISA.RV64.GoSha256

open BtcLean.Impl.Btcd.RiscV (Word State Memory readLE DisjointRead)
open BtcLean.Impl.ISA.Reflect
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Impl.ISA.RV64.Reflect
open BtcLean.Impl.ISA.Core.Sha (chaining progress_size progress_succ block block_size
  message_word)
open Wide (Frozen Leads)

variable {p : Permissions} {lib : Library} {P : Places} {m : Memory} {v : State} {i : Nat}
  {A : Assignment}

/-- The names of the message words have the values of a block. -/
def HasBlock (P : Places) (m : Memory) (i : Nat) (A : Assignment) : Prop :=
  ∀ k < 16, A.free (9 + k) = (block (P.words m) i)[k]!.toBitVec

/-- The state at the head of the loop before block `i`. -/
def AtHead (p : Permissions) (P : Places) (m : Memory) (i : Nat) (v : State) : Prop :=
  Frozen p m v.mem ∧ ∃ A, Stage P m i A ∧ HasBlock P m i A ∧
    loopStart.Holds setting.table A setting.shapes v

/-- The state after the last block. -/
structure AtEnd (p : Permissions) (P : Places) (m : Memory) (v : State) : Prop where
  /-- Control has reached the epilogue. -/
  pc : v.pc = 0x3f6b42
  /-- The stack pointer. -/
  low : v.regs 2 = P.low
  /-- The goroutine. -/
  routine : v.regs 27 = P.routine
  /-- Only writable bytes have changed. -/
  frozen : Frozen p m v.mem
  /-- The chaining words. -/
  state : chaining v.mem P.state = P.after m P.count

/-- The checked run applies to each block. -/
theorem Stage.fits (stage : Stage P m i A) (ready : P.Ready p m) (lt : i < P.count)
    (keep : Frozen p m v.mem) : setting.WideFits A p v.mem where
  ready := table_ready
  layout := stage.layout ready lt
  loaded := (ready.data.frozen keep).code

/-- The number of chaining words. -/
theorem Places.after_size (P : Places) (m : Memory) (i : Nat) : (P.after m i).size = 8 :=
  progress_size (by simp [chaining]) i

/-- The chaining words for the next block. -/
private theorem next_words (stage : Stage P m i A) (has : HasBlock P m i A) :
    Words setting.table A (P.after m (i + 1)) news := by
  rw [Places.after, progress_succ]
  refine Reflect.Sha256.compress_run table_ready ?_ ?_ news_eq
  · exact names_words table_opens (by decide) (by decide) (by decide) (P.after_size m i) stage.words
  · exact names_words table_opens (by decide) (by decide) (by decide) (block_size _ _) has

/-- The addresses and names for the next block. -/
private theorem next_stage (stage : Stage P m i A) (has : HasBlock P m i A)
    (fresh : Nat → BitVec 32) :
    Stage P m (i + 1) (A.renew setting.table [0, 0, 0, 64] news fresh) := by
  have zero (a : Word) : a + BitVec.ofNat 64 0 = a := BitVec.add_zero a
  refine ⟨(zero _).trans stage.low, (zero _).trans stage.state, ?_, (zero _).trans stage.stop,
    (zero _).trans stage.routine, fun k lt => ?_⟩
  · change A.base 3 + BitVec.ofNat 64 64 = _
    rw [stage.chunk, BitVec.add_assoc, ← BitVec.ofNat_add]
    rfl
  · have den := (next_words stage has).den k
    change ite _ _ _ = _
    rw [ite_eq_left ⟨by omega, by rw [news_length]; omega⟩, show 1 + k - 1 = k by omega, den]

private theorem reverse_twice (x : BitVec 32) : reverse (reverse x) = x := by
  unfold reverse
  bv_decide

/-- The message has the words of a block in memory. -/
theorem block_memory (ready : P.Ready p m) (keep : Frozen p m v.mem) (lt : i < P.count) {k : Nat}
    (small : k < 16) : (readLE v.mem (P.chunk + BitVec.ofNat 64 (64 * i) +
      BitVec.ofNat 64 (4 * k)) 4).truncate 32 = reverse ((block (P.words m) i)[k]!.toBitVec) := by
  have size : (BitVec.ofNat 64 (64 * P.count)).toNat = 64 * P.count := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ready.size]
  have word := message_word m P.chunk (BitVec.ofNat 64 (64 * P.count)) small (b := i)
    (by rw [size]; omega)
  rw [Core.Sha.argument_slice, size] at word
  rw [Places.words, word, reverse_twice, BitVec.add_assoc, ← BitVec.ofNat_add,
    keep.part ready.chunkFixed (by omega)]

/-- The words of the next block are in place. -/
private theorem next_head (stage : Stage P m i A) (has : HasBlock P m i A) (ready : P.Ready p m)
    (keep : Frozen p m v.mem) (lt : i + 1 < P.count)
    (held : again.Holds setting.table A setting.shapes v) : AtHead p P m (i + 1) v := by
  have next := next_stage stage has fun k => (block (P.words m) (i + 1))[k - 9]!.toBitVec
  have has' : HasBlock P m (i + 1) (A.renew setting.table [0, 0, 0, 64] news
      fun k => (block (P.words m) (i + 1))[k - 9]!.toBitVec) := by
    intro k small
    change ite _ _ _ = _
    rw [news_length, ite_eq_right (by omega), Nat.add_sub_cancel_left]
  refine ⟨keep, _, next, has', Setting.renews_holds again_loop held.regs held.cells
    (fun s at_ j inside => ?_) (held.pc.trans (by rw [state_pcs.2]))⟩
  obtain rfl : Shape.mk 3 0 64 1 false = s := by simpa [setting, blockShapes] using at_
  rw [Shape.read_view (by simp at inside ⊢; omega), Shape.start, next.chunk]
  refine (pairs_holds (f := .reversed) (first := 9) (count := 8)).mpr (fun k small => ?_) j
    (by simp at inside; omega)
  rw [den_reversed_name table_opens (by decide) (by omega) (by omega), has' k (by omega),
    ← block_memory ready keep lt (by omega), BitVec.add_zero]

private theorem end_test (ready : P.Ready p m) (lt : i < P.count) :
    (P.chunk + BitVec.ofNat 64 (64 * P.count) + BitVec.ofNat 64 0 ==
      P.chunk + BitVec.ofNat 64 (64 * i) + BitVec.ofNat 64 64) = decide (i + 1 = P.count) := by
  have size := ready.size
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, BitVec.add_assoc, BitVec.add_assoc,
    ← BitVec.ofNat_add, ← BitVec.ofNat_add, BitVec.add_right_inj, ← BitVec.toNat_inj,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]
  omega

/-- The chaining words after a block. -/
private theorem last_words (stage : Stage P m i A) (has : HasBlock P m i A)
    (held : last.cells.Holds setting.table A setting.shapes v.mem) :
    chaining v.mem P.state = P.after m (i + 1) := by
  have row : ∀ j < 4, (nth Cells.unknown j (pairs (fun i => nth (.const 0) i news) 0 4)).Holds
      setting.table A (readLE v.mem (P.state + BitVec.ofNat 64 (8 * j)) 8) := by
    intro j lt
    have cell := held 1 ⟨2, 0, 32, 8, true⟩ rfl j (by simp; omega)
    rw [Shape.read_view (by simp; omega), Shape.start, stage.state, BitVec.add_zero] at cell
    exact Cells.fitsRow_holds last_state j cell
  refine Array.ext (by rw [Places.after_size]; simp [chaining]) fun k lt lt' => ?_
  have small : k < 8 := by simpa [chaining] using lt
  have word := pairs_holds.mp row k small
  rw [Nat.zero_add, (next_words stage has).den k, getElem!_pos _ k lt'] at word
  simp only [chaining, Array.getElem_ofFn]
  exact congrArg UInt32.ofBitVec word

/-- One pass through the loop. -/
theorem iteration (ready : P.Ready p m) (lt : i < P.count) (head : AtHead p P m i v) :
    Leads p lib v fun w =>
      if i + 1 = P.count then AtEnd p P m w else AtHead p P m (i + 1) w := by
  obtain ⟨keep, A, stage, has, held⟩ := head
  refine (last.leads A _ lib v (stage.fits ready lt keep) held).bind fun w ⟨done, frame⟩ => ?_
  have keep' : Frozen p m w.mem := keep.trans frame
  have code := (stage.fits ready lt keep').loaded
  have test : (w.regs 28 == w.regs 29) = decide (i + 1 = P.count) := by
    rw [show w.regs 28 = _ from Value.fits_holds last_end (done.regs 28),
      show w.regs 29 = _ from Value.fits_holds last_chunk (done.regs 29), stage.stop, stage.chunk]
    exact end_test ready lt
  by_cases final : i + 1 = P.count
  · simp only [final, ite_true]
    refine (Setting.wide_branch (taken := true) code done state_pcs.1 fetch_loop (by decide)
      (congrArg some (test.trans (decide_eq_true final)))).mono fun x ⟨at_, frozen⟩ => ?_
    have frame' : Frozen p w.mem x.mem := by rw [frozen]; exact .refl
    have same := Bool.and_eq_true_iff.mp last_kept
    have zero (a : Word) : a + BitVec.ofNat 64 0 = a := BitVec.add_zero a
    refine ⟨at_.pc.trans (by rw [targets.1]; rfl), ?_, ?_, keep'.trans frame', ?_⟩
    · exact (Value.fits_holds same.1 (at_.regs 2)).trans ((zero _).trans stage.low)
    · exact (Value.fits_holds same.2 (at_.regs 27)).trans ((zero _).trans stage.routine)
    · rw [← final]
      exact last_words stage has at_.cells
  · simp only [final, ite_false]
    refine (Setting.wide_branch (taken := false) code done state_pcs.1 fetch_loop (by decide)
      (congrArg some (test.trans (decide_eq_false final)))).bind fun x ⟨at_, frozen⟩ => ?_
    have frame' : Frozen p w.mem x.mem := by rw [frozen]; exact .refl
    have ⟨regs, cells⟩ := Snapshot.fitsData_holds last_back at_.regs at_.cells
    have at_ : back.Holds setting.table A setting.shapes x :=
      ⟨at_.pc.trans (by rw [← targets.2]), regs, cells⟩
    have keep2 := keep'.trans frame'
    refine (again.leads A _ lib x (stage.fits ready lt keep2) at_).mono
      fun y ⟨back, frame''⟩ => ?_
    exact next_head stage has ready (keep2.trans frame'') (by omega) back

end BtcLean.Impl.ISA.RV64.GoSha256
