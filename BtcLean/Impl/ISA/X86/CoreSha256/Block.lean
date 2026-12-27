import BtcLean.Impl.ISA.X86.CoreSha256.Iteration

/-!
  # Core's SHA-256 block function on x86-64

  The linked x86-64 code of the portable `sha256::Transform` computes the
  compression function in `BtcLean/Crypto` for each block of a message.

  Checked claims:

  * the function returns to its caller with the chaining words after all blocks
  * it keeps the registers of the System V convention
  * it only changes the chaining words and 200 bytes below the return address
-/

namespace BtcLean.Impl.ISA.X86.CoreSha256

open BtcLean.Impl.Btcd.RiscV (Word readLE)
open BtcLean.Impl.ISA.Core.Sha (chaining rounds block)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Reflect
open BtcLean.Impl.ISA.X86.Reflect
open Wide (Returned Within)

variable {p : Permissions} {lib : Library} {u v : State}

/-- The words and addresses at the entry. -/
def entryAssignment (u : State) : Assignment where
  free k := if k ≤ 8 then (chaining u.mem (u.regs 7))[k - 1]!.toBitVec
    else (block (messageWords u) 0)[k - 9]!.toBitVec
  base b := match b with
    | 0 => 0
    | 1 => u.fsBase
    | 2 => u.regs 4 - 200
    | 3 => u.regs 7
    | 4 => u.regs 6
    | 5 => u.regs 2
    | 6 => readLE u.mem (u.fsBase + 0x28) 8
    | 7 => readLE u.mem (u.regs 4) 8
    | b => u.regs (b - 100)
  origin := rfl

private theorem entry_stage : Stage u 0 0 (entryAssignment u) where
  segment := rfl
  low := rfl
  state := rfl
  chunk := (BitVec.add_zero _).symm
  left := (BitVec.sub_zero _).symm
  guard := rfl
  link := rfl
  kept j lt := by
    rw [show 100 + j = 92 + j + 8 by omega]
    change u.regs (92 + j + 8 - 100) = _
    congr 1
    omega
  words k lt := by
    change ite _ _ _ = _
    rw [ite_eq_left (by omega), Nat.add_sub_cancel_left]
    rfl

private theorem entry_block : HasBlock u 0 (entryAssignment u) := by
  intro k lt
  change ite _ _ _ = _
  rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]

private theorem chaining_word (u : State) {k : Nat} (lt : k < 8) :
    (chaining u.mem (u.regs 7))[k]!.toBitVec =
      (readLE u.mem (u.regs 7 + BitVec.ofNat 64 (4 * k)) 4).truncate 32 := by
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
private theorem entry_holds (call : TransformCall p u) :
    transformStart.Holds setting.table (entryAssignment u) setting.shapes u := by
  have stage : Stage u 0 0 (entryAssignment u) := entry_stage
  refine ⟨call.pc, fun i => ?_, trivial, fun i s at_ j inside => ?_, rfl⟩
  · change (nth Cells.unknown i transformStart.regs).Holds _ _ (u.regs i)
    by_cases lt : i < 49
    · rw [transformStart, nth_map _ _ (x := i) (by simp [lt])]
      match i with
      | 4 => exact (BitVec.sub_add_cancel (u.regs 4) 200).symm
      | 2 | 6 | 7 => exact (BitVec.add_zero _).symm
      | 0 | 1 | 3 | 5 | i + 8 => exact ((BitVec.add_zero _).trans (stage.kept _ lt)).symm
    · rw [length_nth _ (by simpa [transformStart] using lt)]
      trivial
  · match i, at_ with
    | 0, at_ =>
      change (nth _ j (List.replicate 25 (Cell.whole .top))).Holds _ _ _
      rw [unknown_row]
      trivial
    | 1, at_ =>
      obtain rfl : Shape.mk 2 200 8 1 false = s := by simpa [setting, transformShapes] using at_
      obtain rfl : j = 0 := by simp at inside; omega
      rw [Shape.read_view (by simp), Shape.start, stage.low]
      refine Eq.trans ?_ (BitVec.add_zero _).symm
      exact congrArg (readLE u.mem · 8)
        ((BitVec.add_zero _).trans (BitVec.sub_add_cancel (u.regs 4) 200))
    | 2, at_ =>
      obtain rfl : Shape.mk 3 0 32 1 true = s := by simpa [setting, transformShapes] using at_
      rw [Shape.read_view (by simp at inside ⊢; omega), Shape.start, stage.state, BitVec.add_zero]
      refine (pairs_holds (f := .name) (first := 1) (count := 4)).mpr (fun k small => ?_) j
        (by simp at inside; omega)
      rw [den_name table_opens (by decide) (by omega) (by omega), stage.words k (by omega)]
      exact (chaining_word u (by omega)).symm
    | 3, at_ =>
      obtain rfl : Shape.mk 4 0 64 1 false = s := by simpa [setting, transformShapes] using at_
      rw [Shape.read_view (by simp at inside ⊢; omega), Shape.start, stage.chunk, BitVec.add_zero]
      refine (pairs_holds (f := .reversed) (first := 9) (count := 8)).mpr (fun k small => ?_) j
        (by simp at inside; omega)
      rw [den_reversed_name table_opens (by decide) (by omega) (by omega),
        entry_block k (by omega), ← block_memory call .refl call.some (by omega)]
    | 4, at_ =>
      obtain rfl : Shape.mk 1 0x28 8 1 false = s := by simpa [setting, transformShapes] using at_
      obtain rfl : j = 0 := by simp at inside; omega
      rw [Shape.read_view (by simp), Shape.start, stage.segment]
      refine Eq.trans ?_ (BitVec.add_zero _).symm
      exact congrArg (readLE u.mem · 8) (BitVec.add_zero _)
    | i + 5, at_ => simp [setting, transformShapes] at at_

private theorem open_test {x : Word} (pos : 0 < x.toNat) :
    (Wide.bits (x &&& x)).test 4 = some false := by
  change some (x &&& x == 0) = _
  rw [BitVec.and_self]
  congr 1
  refine beq_eq_false_iff_ne.mpr fun eq => ?_
  rw [eq] at pos
  exact absurd pos (by decide)

/-- The function reaches the head of the loop. -/
private theorem enter (call : TransformCall p u) :
    Wide.Leads (p.limit (Within (transformWrites u))) lib u (AtHead p u 0) := by
  have stage : Stage u 0 0 (entryAssignment u) := entry_stage
  refine (entry.leads _ _ lib u (stage.fits call call.some .refl) (entry_holds call)).bind
    fun v ⟨at_, kept⟩ => ?_
  have count : v.regs 2 = u.regs 2 :=
    (Cell.fits_holds entry_count (at_.regs 2)).trans (BitVec.add_zero _)
  have low : entry.pc + 3 < 2 ^ 47 ∧ first.pc < 2 ^ 47 := by decide +kernel
  refine (Setting.branch (next := first) (c := false) (stage.fits call call.some kept) at_
    fetch_test ⟨trivial, trivial⟩ (f := Wide.bits (v.regs 2 &&& v.regs 2)) (by
      change some _ = some _
      congr 3) fetch_skip (open_test (by rw [count]; exact call.some)) low targets.1
    entry_first.1 entry_first.2).bind fun w ⟨at_, mem⟩ => ?_
  have kept' : Kept p u w.mem := mem ▸ kept
  refine (head.leads _ _ lib w (stage.fits call call.some kept') at_).mono
    fun x ⟨at_, frame⟩ => ?_
  exact ⟨kept'.trans frame, _, stage, entry_block, Snapshot.fits_holds head_loop at_⟩

/-- The last part of the function restores the registers and returns. -/
private theorem finish (call : TransformCall p u) (at_ : AtEnd p u v) :
    Wide.Leads p lib v (Returned Wide.saved u (transformWrites u) fun _ m =>
      chaining m (u.regs 7) = rounds (chaining u.mem (u.regs 7))
        (ShaReply.argument u.mem (u.regs 6) (64 * u.regs 2))) := by
  obtain ⟨kept, A, stage, held⟩ := at_
  have lt : (u.regs 2).toNat - 1 < (u.regs 2).toNat := by
    have := call.some
    omega
  refine (done.leads A _ lib v (stage.fits call lt kept) held).unlimited.bind
    fun w ⟨at_, frame⟩ => ?_
  have kept' : Kept p u w.mem := kept.trans frame
  have fits := stage.fits call lt kept'
  refine Setting.returned (G := setting) (A := A) ⟨fits.ready, fits.layout.unlimited,
    fits.loaded.mapped, fits.loaded.executable⟩ at_ fetch_return done_top
    (by rw [stage.low]; exact BitVec.sub_add_cancel _ _) done_regs stage.kept stage.segment
    call.forward call.back.1 call.back.2 (Wide.changes_of_frozen kept') call.clear ?_
  have row : ∀ j < 4, (nth Cells.unknown j (pairs .name 1 4)).Holds setting.table A
      (readLE w.mem (u.regs 7 + BitVec.ofNat 64 (8 * j)) 8) := by
    intro j lt
    have cell := at_.cells 2 ⟨3, 0, 32, 1, true⟩ rfl j (by simp; omega)
    rw [Shape.read_view (by simp; omega), Shape.start, stage.state, BitVec.add_zero] at cell
    exact Cells.fitsRow_holds done_state j cell
  have words := pairs_holds.mp row
  have size : (stateAfter u (u.regs 2).toNat).size = 8 :=
    Core.Sha.progress_size (by simp [chaining]) _
  have all : rounds (chaining u.mem (u.regs 7))
      (ShaReply.argument u.mem (u.regs 6) (64 * u.regs 2)) =
        stateAfter u (u.regs 2).toNat := by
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
theorem transform_leads (call : TransformCall p u) :
    Wide.Leads p lib u (Returned Wide.saved u (transformWrites u) fun _ m =>
      chaining m (u.regs 7) = rounds (chaining u.mem (u.regs 7))
        (ShaReply.argument u.mem (u.regs 6) (64 * u.regs 2))) := by
  have loop_ : ∀ (left i : Nat) (v : State), left + i + 1 = (u.regs 2).toNat → AtHead p u i v →
      Wide.Leads (p.limit (Within (transformWrites u))) lib v (AtEnd p u) := by
    intro left
    induction left with
    | zero =>
      intro i v last head
      refine (iteration call (by omega) head).mono fun w done => ?_
      rwa [ite_eq_left (by omega)] at done
    | succ left ih =>
      intro i v more head
      refine (iteration call (by omega) head).bind fun w next => ?_
      rw [ite_eq_right (by omega)] at next
      exact ih (i + 1) w (by omega) next
  have some := call.some
  exact ((enter call).bind fun v head =>
    loop_ ((u.regs 2).toNat - 1) 0 v (by omega) head).unlimited.bind fun v => finish call

end BtcLean.Impl.ISA.X86.CoreSha256
