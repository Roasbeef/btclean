import BtcLean.Impl.ISA.SameStore
import BtcLean.Impl.ISA.X86.NipBlocks

/-!
  # The blocks of btcd's nipN that move records on x86-64

  For an index above zero nipN moves the records over the removed item. It has
  separate code for the lowest item and for an item between two others.
-/

namespace BtcLean.Impl.ISA.X86.Nip

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.ScriptStack (Owned Holds ranges)
open BtcLean.Impl.ISA.Spend (ErrorAt)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.StackPush (slot)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Pop (here layout)

set_option maxRecDepth 32768

variable {p : Permissions} {H : GoHeap} {rs : List (Word × Nat)} {sp g stk main link : Word}
  {depth slots cost : Nat} {I : Word → Prop} {start first : Memory} {xs hi lo : List Item}
  {x : Item} {l : Segwit.Fields} {i : Int} {s : State}

/-- The words that the routine saves before it moves the records. -/
def saved (link stk : Word) (x : Item) : Segwit.Fields :=
  [(80, 8, x.ptr), (40, 8, word x.bytes.length), (48, 8, word x.cap), (144, 8, stk), (136, 8, link)]

/-- Another index makes the routine save the record and go on with the lowest
item or with one between two others. -/
theorem split
    (b : StackStage p H layout rs sp g depth I start first stk main slots [(136, 8, link)] cost
      (hi ++ x :: lo) s.mem)
    (code : Linked p I start (here, btcdAMD64NipN)) (user : Canonical p)
    (run : Runs (here + 160) sp g s) (r : Read stk main hi.length lo.length x s.regs)
    (some' : 0 < hi.length) :
    CheckedArrives p s fun u =>
      StackStage p H layout rs sp g depth I start first stk main slots (saved link stk x) cost
        (hi ++ x :: lo) u.mem ∧
      Read stk main hi.length lo.length x u.regs ∧ u.regs 12 = word (hi.length + lo.length) ∧
      (lo = [] ∧ Runs (here + 470) sp g u ∨ 0 < lo.length ∧ Runs (here + 214) sp g u) := by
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
  go_step text run [r.stack, r.index, r.count, less]
  have one : (!(word hi.length == 0)) = true := by
    rw [Bool.not_eq_true', beq_eq_false_iff_ne]
    intro zero
    have := (word_eq_iff (a := hi.length) (b := 0) (by omega) (by decide)).mp zero
    omega
  rw [one, ite_eq_left rfl]
  go_step text run [r.stack]
  go_put user code k text 144 8 stk rfl
  go_step text run [r.room]
  go_put user code k text 48 8 (word x.cap) rfl
  go_step text run [r.size]
  go_put user code k text 40 8 (word x.bytes.length) rfl
  go_step text run [r.item]
  go_put user code k text 80 8 x.ptr rfl
  go_step text run [r.count, r.index, less]
  have next := b.turn k
  have regs : Read stk main hi.length lo.length x
      (put s.regs 12 (word (hi.length + lo.length))) :=
    ⟨r.stack, r.room, r.index, r.count, r.above, r.table, r.own, r.units, r.item, r.size⟩
  have run' {pc : Word} {f : Flags} {m : Memory} :
      Runs pc sp g ⟨pc, put s.regs 12 (word (hi.length + lo.length)), f, m, s.fsBase⟩ :=
    ⟨rfl, run.stack, run.thread, run.low, run.high⟩
  by_cases last : lo = []
  · subst last
    rw [ite_eq_left (by simp)]
    exact ⟨by dsimp only; decide, _, .refl, next, regs, rfl, .inl ⟨rfl, run'⟩⟩
  have above := List.length_pos_iff.mpr last
  rw [ite_eq_right (by
    rw [beq_iff_eq, word_eq_iff (by omega) (by omega)]
    omega)]
  exact ⟨by dsimp only; decide, _, .refl, next, regs, rfl, .inr ⟨above, run'⟩⟩

/-- The removed item is the lowest one. The routine moves all others down. -/
theorem lowest
    (b : StackStage p H layout rs sp g depth I start first stk main slots (saved link stk x) cost
      (hi ++ [x]) s.mem)
    (code : Linked p I start (here, btcdAMD64NipN)) (user : Canonical p) (deep : 8 ≤ depth)
    (run : Runs (here + 470) sp g s) (r : Read stk main hi.length 0 x s.regs)
    (many : s.regs 12 = word hi.length) :
    CheckedArrives p s fun u => ∃ m,
      StackStage p H layout rs sp g depth I start first stk main slots
        ((72, 8, word hi.length) :: saved link stk x) cost (hi ++ [x]) m ∧
      Enters btcdAMD64TypedSliceCopyBase (here + 503) sp g m u ∧
      u.regs 0 = btcdAMD64ByteSliceTypeBase ∧ u.regs 3 = main ∧ u.regs 7 = main + 24 ∧
      u.regs 1 = word (hi.length + 1) ∧ u.regs 6 = word hi.length := by
  have ex := code.1
  have k := b.stage.kept
  have text := code.now k.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [many]
  go_put user code k text 72 8 (word hi.length) rfl
  go_step text run [r.table, r.count, many]
  exact ⟨k.below user deep, by dsimp only; decide, _, .refl, _, b.turn k,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩,
    show here + 2243232#64 = btcdAMD64ByteSliceTypeBase by decide, rfl, rfl, rfl, rfl⟩

/-- The routine stores the length after it moved the records above the lowest
item. -/
theorem lowered
    (b : StackBody p H layout rs sp g depth I start first stk main slots
      ((72, 8, word hi.length) :: saved link stk x) cost hi s.mem)
    (code : Linked p I start (here, btcdAMD64NipN)) (user : Canonical p)
    (run : Runs (here + 503) sp g s) :
    CheckedArrives p s fun u =>
      StackStage p H layout rs sp g depth I start first stk main slots
        ((72, 8, word hi.length) :: saved link stk x) cost hi u.mem ∧
      Runs (here + 529) sp g u := by
  have ex := code.1
  have k := b.stage.kept
  have text := code.now k.frame
  dsimp only at text ex
  have w144 := known% k 144 8 stk
  have w72 := known% k 72 8 (word hi.length)
  refine from_pc run.pc ?_
  go_step text run [w144, w72, b.body.limit]
  have room := b.body.room
  have small := b.owned.small
  refine ⟨k.get user 144 8 (by decide), user.read b.owned.fixed.2.1,
    k.get user 72 8 (by decide), ?_⟩
  rw [ite_eq_right (by
    rw [decide_eq_true_eq, word, word, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega)]
  go_step text 529 run []
  refine b.setCount user code rfl rfl fun q next text => ?_
  exact ⟨by dsimp only; decide, _, .refl, next, rfl, run.stack, run.thread, run.low, run.high⟩

/-- The sign of a negative difference selects every bit. The code uses it to
keep an address inside the array. -/
theorem mask {a b : Nat} (less : a < b) (small : b < 2 ^ 31) (v : Word) :
    (word a - word b).sshiftRight 63 &&& v = v := by
  have neg : (word a - word b).slt 0 := by
    have ha : word a < 0x80000000#64 := by rw [BitVec.lt_def, word, BitVec.toNat_ofNat]; simp; omega
    have hb : word b < 0x80000000#64 := by rw [BitVec.lt_def, word, BitVec.toNat_ofNat]; simp; omega
    have hl : word a < word b := by
      rw [BitVec.lt_def, word, word, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
    bv_decide
  bv_decide

/-- The same choice with a negated positive number. -/
theorem negated {a : Nat} (some' : 0 < a) (small : a < 2 ^ 31) (v : Word) :
    (-word a).sshiftRight 63 &&& v = v := by
  have eq := mask some' small v
  rwa [show word 0 - word a = -word a from BitVec.zero_sub _] at eq

/-- The routine stores a small length and prepares the move of the records
above the item. -/
theorem middle
    (b : StackStage p H layout rs sp g depth I start first stk main slots (saved link stk x) cost
      (hi ++ x :: lo) s.mem)
    (code : Linked p I start (here, btcdAMD64NipN)) (user : Canonical p) (deep : 8 ≤ depth)
    (run : Runs (here + 214) sp g s) (r : Read stk main hi.length lo.length x s.regs)
    (many : s.regs 12 = word (hi.length + lo.length)) (some' : 0 < hi.length) :
    CheckedArrives p s fun u => ∃ m,
      StackBody p H layout rs sp g depth I start first stk main slots
        ((96, 8, main) :: (64, 8, word (hi.length + lo.length)) :: (72, 8, word slots) ::
          saved link stk x) cost (hi ++ x :: lo) m ∧
      Enters btcdAMD64TypedSliceCopyBase (here + 399) sp g m u ∧
      u.regs 0 = btcdAMD64ByteSliceTypeBase ∧ u.regs 3 = slot main lo.length ∧
      u.regs 7 = slot main (lo.length + 1) ∧ u.regs 1 = word hi.length ∧
      u.regs 6 = word hi.length := by
  have ex := code.1
  have k := b.stage.kept
  have text := code.now k.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  have room := b.holds.room
  rw [List.length_append, List.length_cons] at room
  have few := b.owned.small
  go_step text run [r.stack, r.own, b.holds.limit]
  refine ⟨user.read b.owned.fixed.2.1, b.body.wrongCount user code rfl fun q _ next text => ?_⟩
  have k := next.stage.kept
  have upper : word (hi.length + 1 + lo.length) - word (lo.length + 1) = word hi.length := by
    rw [show hi.length + 1 + lo.length = lo.length + 1 + hi.length by omega, count_sub]
  have start' : main + word (8 * (3 * (lo.length + 1))) = slot main (lo.length + 1) := by
    rw [slot, ← Nat.mul_assoc]
  go_step text run [r.stack, r.units, r.above, r.count, r.table, octuple, next.body.limit,
    next.body.table, many, mask (a := lo.length + 1) (b := slots) (by omega) few, upper, start']
  refine ⟨user.read next.owned.fixed.2.1, user.read next.owned.fixed.1.1, ?_⟩
  rw [ite_eq_left (by
    rw [Bool.not_eq_true', decide_eq_false_iff_not, word, word, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat]
    omega)]
  go_step text run []
  go_put user code k text 72 8 (word slots) rfl
  go_step text run [many]
  go_put user code k text 64 8 (word (hi.length + lo.length)) rfl
  go_step text run []
  go_put user code k text 96 8 main rfl
  have free : word slots - word (lo.length + 1) + 1 = word (slots - lo.length) := by
    rw [word, word, word]; bv_omega
  have above : word (hi.length + lo.length) - word (lo.length + 1) + 1 = word hi.length := by
    rw [word, word, word]; bv_omega
  have low : word (8 * (3 * (lo.length + 1))) + -24 = word (24 * lo.length) := by
    rw [word, word]; bv_omega
  go_step text run [many, free, above, low,
    negated (a := slots - lo.length) (by omega) (by omega), BitVec.add_comm _ main]
  exact ⟨k.below user deep, by dsimp only; decide, _, .refl, _, next.turn k,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩,
    show here + 2243232#64 = btcdAMD64ByteSliceTypeBase by decide, rfl, rfl, rfl, rfl⟩
/-- The routine stores the final length and the unchanged header after it moved
the records above an inner item. -/
theorem joined
    (b : StackBody p H layout rs sp g depth I start first stk main slots
      ((96, 8, main) :: (64, 8, word (hi.length + lo.length)) :: (72, 8, word slots) ::
        saved link stk x) cost (hi ++ lo) s.mem)
    (code : Linked p I start (here, btcdAMD64NipN)) (user : Canonical p)
    (quiet : Quiet p I start) (run : Runs (here + 399) sp g s) :
    CheckedArrives p s fun u =>
      StackStage p H layout rs sp g depth I start first stk main slots
        ((96, 8, main) :: (64, 8, word (hi.length + lo.length)) :: (72, 8, word slots) ::
          saved link stk x) cost (hi ++ lo) u.mem ∧
      Runs (here + 529) sp g u := by
  have ex := code.1
  have k := b.stage.kept
  have text := code.now k.frame
  dsimp only at text ex
  have w64 := known% k 64 8 (word (hi.length + lo.length))
  have w144 := known% k 144 8 stk
  refine from_pc run.pc ?_
  go_step text run [w64, w144]
  refine ⟨k.get user 64 8 (by decide), k.get user 144 8 (by decide),
    b.setCount user code rfl (congrArg word (List.length_append).symm) fun q next text => ?_⟩
  have k := next.stage.kept
  have w72 := known% k 72 8 (word slots)
  have w96 := known% k 96 8 main
  have flag : here + 8626320#64 = btcdAMD64Barrier := by decide
  go_step text run [w72, next.holds.limit]
  refine ⟨k.get user 72 8 (by decide), user.write (next.owned.write.field 16 8 (by decide)), ?_⟩
  rw [store_same next.holds.limit]
  go_step text run []
  rw [flag, quiet.now k.frame, ite_eq_right (by decide)]
  refine ⟨user.read (by simpa using (quiet.1.mono fun _ r => r.1).field 0 4 (by decide)), ?_⟩
  go_step text run [w96]
  refine ⟨k.get user 96 8 (by decide), ?_⟩
  go_step text run []
  refine ⟨user.write (by
    simpa using next.owned.write.field 0 8 (by decide)), ?_⟩
  rw [store_same next.holds.table]
  go_step text 529 run []
  exact ⟨by dsimp only; decide, _, .refl, next, rfl, run.stack, run.thread, run.low, run.high⟩

end BtcLean.Impl.ISA.X86.Nip
