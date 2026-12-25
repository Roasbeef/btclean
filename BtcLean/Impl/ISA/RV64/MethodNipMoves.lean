import BtcLean.Impl.ISA.SameStore
import BtcLean.Impl.ISA.RV64.MethodNipBlocks

/-!
  # The blocks of btcd's nipN that move records on RV64

  For an index above zero nipN moves the records over the removed item. It has
  separate code for the lowest item and for an item between two others.
-/

namespace BtcLean.Impl.ISA.RV64.Method.Nip

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.StackPush (slot)
open BtcLean.Impl.ISA.StackWords
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {H : GoHeap} {rs : List (Word × Nat)} {sp g stk main link : Word}
  {depth slots cost : Nat} {I : Word → Prop} {start first : Memory} {xs hi lo : List Item}
  {x : Item} {l : Segwit.Fields} {s : State}

/-- The words that the routine saves before it moves the records. -/
def saved (link stk : Word) (x : Item) : Segwit.Fields :=
  [(88, 8, x.ptr), (48, 8, word x.bytes.length), (56, 8, word x.cap), (144, 8, stk), (0, 8, link)]

/-- Another index makes the routine save the record and go on with the lowest
item or with one between two others. -/
theorem split
    (b : StackStage p H layout rs sp g depth I start first stk main slots [(0, 8, link)] cost
      (hi ++ x :: lo) s.mem)
    (code : Linked p I start (here, btcdRV64NipN)) (run : Runs (here + 162) sp g s)
    (r : Read stk main hi.length lo.length x s.regs) (some' : 0 < hi.length) :
    CheckedArrives p s fun u =>
      StackStage p H layout rs sp g depth I start first stk main slots (saved link stk x) cost
        (hi ++ x :: lo) u.mem ∧
      Read stk main hi.length lo.length x u.regs ∧ u.regs 14 = word (hi.length + lo.length) ∧
      (lo = [] ∧ Runs (here + 374) sp g u ∨ 0 < lo.length ∧ Runs (here + 194) sp g u) := by
  have ex := code.1
  have k := b.stage.kept
  have text := code.now k.frame
  dsimp only at text ex
  have room := b.holds.room
  rw [List.length_append, List.length_cons] at room
  have small := b.owned.small
  have less : word (hi.length + 1 + lo.length) + -1 = word (hi.length + lo.length) := by
    rw [word, word]; bv_omega
  refine from_pc run.pc ?_
  rv_step text run [r.stack, r.index, r.count, less]
  have one : (word hi.length != 0) = true := by
    rw [bne_iff_ne]
    intro zero
    have := (word_inj (a := hi.length) (b := 0) (by omega) (by decide)).mp zero
    omega
  rw [one, ite_eq_left rfl]
  rv_step text run [r.stack]
  rv_put code k text 144 stk rfl
  rv_step text run [r.item.2.2]
  rv_put code k text 56 (word x.cap) rfl
  rv_step text run [r.item.2.1]
  rv_put code k text 48 (word x.bytes.length) rfl
  rv_step text run [r.item.1]
  rv_put code k text 88 x.ptr rfl
  rv_step text run [r.count, r.index, less]
  have next := b.turn k
  have regs : Read stk main hi.length lo.length x
      (Btcd.RiscV.put s.regs 14 (word (hi.length + lo.length))) :=
    ⟨r.stack, r.index, r.count, r.slots, r.offsets, r.table, r.item⟩
  have run' {pc : Word} {m : Memory} :
      Runs pc sp g ⟨pc, Btcd.RiscV.put s.regs 14 (word (hi.length + lo.length)), m⟩ :=
    ⟨rfl, run.stack, run.thread⟩
  by_cases last : lo = []
  · subst last
    rw [ite_eq_left (by simp)]
    exact ⟨_, .refl, next, regs, rfl, .inl ⟨rfl, run'⟩⟩
  have above := List.length_pos_iff.mpr last
  rw [ite_eq_right (by
    rw [beq_iff_eq, word_inj (by omega) (by omega)]
    omega)]
  exact ⟨_, .refl, next, regs, rfl, .inr ⟨above, run'⟩⟩

/-- The removed item is the lowest one. The routine moves all others down. -/
theorem lowest
    (b : StackStage p H layout rs sp g depth I start first stk main slots (saved link stk x) cost
      (hi ++ [x]) s.mem)
    (code : Linked p I start (here, btcdRV64NipN)) (run : Runs (here + 374) sp g s)
    (r : Read stk main hi.length 0 x s.regs) (many : s.regs 14 = word hi.length) :
    CheckedArrives p s fun u => ∃ m,
      StackStage p H layout rs sp g depth I start first stk main slots
        ((80, 8, word hi.length) :: saved link stk x) cost (hi ++ [x]) m ∧
      Enters btcdRV64TypedSliceCopyTrampolineBase (here + 392) sp g m u ∧
      u.regs 10 = btcdRV64ByteSliceTypeBase ∧ u.regs 11 = main ∧ u.regs 13 = main + 24 ∧
      u.regs 12 = word (hi.length + 1) ∧ u.regs 14 = word hi.length := by
  have ex := code.1
  have k := b.stage.kept
  have text := code.now k.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  rv_step text run [many]
  rv_put code k text 80 (word hi.length) rfl
  rv_step text run [r.table, r.count, many]
  exact ⟨_, .refl, _, b.turn k, ⟨⟨by dsimp only; decide, run.stack, run.thread⟩, rfl, rfl⟩,
    show here + 1846776#64 = btcdRV64ByteSliceTypeBase by decide, r.table, rfl, r.count, many⟩

/-- The routine stores the length after it moved the records above the lowest
item. -/
theorem lowered
    (b : StackBody p H layout rs sp g depth I start first stk main slots
      ((80, 8, word hi.length) :: saved link stk x) cost hi s.mem)
    (code : Linked p I start (here, btcdRV64NipN)) (run : Runs (here + 392) sp g s) :
    CheckedArrives p s fun u =>
      StackStage p H layout rs sp g depth I start first stk main slots
        ((80, 8, word hi.length) :: saved link stk x) cost hi u.mem ∧
      Runs (here + 408) sp g u := by
  have ex := code.1
  have k := b.stage.kept
  have text := code.now k.frame
  dsimp only at text ex
  have w144 := rv_known% k 144 8 stk
  have w80 := rv_known% k 80 8 (word hi.length)
  refine from_pc run.pc ?_
  rv_step text run [w144, w80, b.body.limit]
  have room := b.body.room
  have small := b.owned.small
  refine ⟨k.load 144 (by decide) rfl,
    ⟨lined_add b.owned.lined.1 (by decide), b.owned.fixed.2.1⟩, k.load 80 (by decide) rfl, ?_⟩
  rw [ite_eq_right (by
    rw [decide_eq_true_eq, word, word, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega)]
  rv_step text 408 run []
  refine b.setCount code rfl rfl fun q next text => ?_
  exact ⟨_, .refl, next, rfl, run.stack, run.thread⟩

/-- The routine stores a small length and prepares the move of the records
above the item. -/
theorem middle
    (b : StackStage p H layout rs sp g depth I start first stk main slots (saved link stk x) cost
      (hi ++ x :: lo) s.mem)
    (code : Linked p I start (here, btcdRV64NipN)) (run : Runs (here + 194) sp g s)
    (r : Read stk main hi.length lo.length x s.regs)
    (many : s.regs 14 = word (hi.length + lo.length)) (some' : 0 < hi.length) :
    CheckedArrives p s fun u => ∃ m,
      StackBody p H layout rs sp g depth I start first stk main slots
        ((104, 8, main) :: (72, 8, word (hi.length + lo.length)) :: (80, 8, word slots) ::
          saved link stk x) cost (hi ++ x :: lo) m ∧
      Enters btcdRV64TypedSliceCopyTrampolineBase (here + 316) sp g m u ∧
      u.regs 10 = btcdRV64ByteSliceTypeBase ∧ u.regs 11 = slot main lo.length ∧
      u.regs 13 = slot main (lo.length + 1) ∧ u.regs 12 = word hi.length ∧
      u.regs 14 = word hi.length := by
  have ex := code.1
  have k := b.stage.kept
  have text := code.now k.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  have room := b.holds.room
  rw [List.length_append, List.length_cons] at room
  have few := b.owned.small
  rv_step text run [r.stack, r.slots.2, b.holds.limit]
  refine ⟨⟨lined_add b.owned.lined.1 (by decide), b.owned.fixed.2.1⟩,
    b.body.wrongCount code rfl fun q _ next text => ?_⟩
  have k := next.stage.kept
  have upper : word (hi.length + 1 + lo.length) - word (lo.length + 1) = word hi.length := by
    rw [show hi.length + 1 + lo.length = lo.length + 1 + hi.length by omega, count_sub]
  have keep (v : Word) : v &&& (word (lo.length + 1) - word slots).sshiftRight 63 = v :=
    (BitVec.and_comm _ _).trans (mask (by omega) few v)
  have start' : main + word (24 * (lo.length + 1)) = slot main (lo.length + 1) := rfl
  rv_step text run [r.stack, r.slots.1, r.slots.2, r.offsets.1, r.offsets.2, r.count, r.table,
    next.body.limit, next.body.table, many, keep, upper, start']
  refine ⟨⟨next.owned.lined.1, next.owned.fixed.1.1⟩,
    ⟨lined_add next.owned.lined.1 (by decide), next.owned.fixed.2.1⟩, ?_⟩
  rw [ite_eq_left (by
    rw [decide_eq_true_eq, word, word, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega)]
  rv_step text run []
  rv_put code k text 80 (word slots) rfl
  rv_step text run [many]
  rv_put code k text 72 (word (hi.length + lo.length)) rfl
  rv_step text run []
  rv_put code k text 104 main rfl
  have above : word (hi.length + lo.length) - word (lo.length + 1) + 1 = word hi.length := by
    rw [word, word, word]; bv_omega
  have lower : word (lo.length + 1) - word slots + -1 = word lo.length - word slots := by
    rw [word, word, word]; bv_omega
  have keep (v : Word) : v &&& (word lo.length - word slots).sshiftRight 63 = v :=
    (BitVec.and_comm _ _).trans (mask (by omega) few v)
  have place : main + word (24 * lo.length) = slot main lo.length := rfl
  rv_step text run [r.slots.1, r.offsets.2, many, above, lower, keep, place]
  exact ⟨_, .refl, _, next.turn k, ⟨⟨by dsimp only; decide, run.stack, run.thread⟩, rfl, rfl⟩,
    show here + 1846776#64 = btcdRV64ByteSliceTypeBase by decide, rfl, rfl, rfl, rfl⟩

/-- The routine stores the final length and the unchanged header after it moved
the records above an inner item. -/
theorem joined
    (b : StackBody p H layout rs sp g depth I start first stk main slots
      ((104, 8, main) :: (72, 8, word (hi.length + lo.length)) :: (80, 8, word slots) ::
        saved link stk x) cost (hi ++ lo) s.mem)
    (code : Linked p I start (here, btcdRV64NipN)) (quiet : Quiet p I start)
    (run : Runs (here + 316) sp g s) :
    CheckedArrives p s fun u =>
      StackStage p H layout rs sp g depth I start first stk main slots
        ((104, 8, main) :: (72, 8, word (hi.length + lo.length)) :: (80, 8, word slots) ::
          saved link stk x) cost (hi ++ lo) u.mem ∧
      Runs (here + 408) sp g u := by
  have ex := code.1
  have k := b.stage.kept
  have text := code.now k.frame
  dsimp only at text ex
  have w72 := rv_known% k 72 8 (word (hi.length + lo.length))
  have w144 := rv_known% k 144 8 stk
  refine from_pc run.pc ?_
  rv_step text run [w72, w144]
  refine ⟨k.load 72 (by decide) rfl, k.load 144 (by decide) rfl,
    b.setCount code rfl (congrArg word (List.length_append).symm) fun q next text => ?_⟩
  have k := next.stage.kept
  have w80 := rv_known% k 80 8 (word slots)
  have w104 := rv_known% k 104 8 main
  have flag : here + 8152248#64 = btcdRV64Barrier := by decide
  rv_step text run [w80]
  refine ⟨k.load 80 (by decide) rfl, ⟨lined_add next.owned.lined.1 (by decide),
    next.owned.write.field 16 8 (by decide)⟩, ?_⟩
  rw [show Btcd.RiscV.store64 q (stk + 16) (word slots) = q from store_same next.holds.limit]
  rv_step text run []
  rw [flag, quiet.now k.frame, ite_eq_right (by decide)]
  refine ⟨⟨by decide, (quiet.1.mono fun _ r => r.1)⟩, ?_⟩
  rv_step text run [w104]
  refine ⟨k.load 104 (by decide) rfl, ?_⟩
  rv_step text run []
  refine ⟨⟨next.owned.lined.1, by simpa using next.owned.write.field 0 8 (by decide)⟩, ?_⟩
  rw [show Btcd.RiscV.store64 q stk main = q from store_same next.holds.table]
  rv_step text 408 run []
  exact ⟨_, .refl, next, rfl, run.stack, run.thread⟩

end BtcLean.Impl.ISA.RV64.Method.Nip
