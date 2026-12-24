import BtcLean.Impl.ISA.GoSource
import BtcLean.Impl.ISA.RV64.EngineHeaders
import BtcLean.Impl.ISA.StackImages
import BtcLean.Impl.ISA.StackPush
import BtcLean.Impl.ISA.X86.GoPrologue
import BtcLean.Impl.ISA.X86.GoStage

/-!
  # The removal of the top stack item on x86-64

  btcd's opcodes pop an item with nipN and the index zero. The routine only
  lowers the length of the stack and returns the slice header of the item.

  Checked claims:
  * Every run with at least one item returns the header of the top item and a
    nil error. Apart from the runtime only the length of the stack changes.
-/

namespace BtcLean.Impl.ISA.X86.Pop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

/-- The linked address of the routine. -/
abbrev here : Word := btcdAMD64NipNBase

/-- The frame of the routine and its two argument slots. -/
abbrev layout : Layout := ⟨136, 16⟩

variable {p : Permissions} {H : GoHeap} {sp g stk main ptr len cap link : Word} {depth n : Nat}
  {I : Word → Prop} {start first : Memory} {s : State}

/-- The address of the top slot in the way the code computes it. -/
theorem top_slot (n : Nat) : (word (n + 1) + word (n + 1) <<< 1) <<< 3 + -24 = word (24 * n) + 0 ∧
    (word (n + 1) + word (n + 1) <<< 1) <<< 3 + -16 = word (24 * n) + 8 ∧
    (word (n + 1) + word (n + 1) <<< 1) <<< 3 + -8 = word (24 * n) + 16 := by
  rw [word, word, BitVec.ofNat_add, BitVec.ofNat_mul]
  generalize BitVec.ofNat 64 n = x
  refine ⟨?_, ?_, ?_⟩ <;> bv_decide

/-- The routine loads the header of the top item. -/
theorem load (b : Stage p H layout [(stk + 8, 8)] sp g depth I start first [(136, 8, link)] 0 s.mem)
    (code : Linked p I start (here, btcdAMD64NipN)) (user : Canonical p)
    (canonical : link.toNat < 2 ^ 47) (run : Runs here (sp + word 136) g s) (at_ : s.regs 0 = stk)
    (index : s.regs 3 = 0) (header : Source p H ⟨sp, depth, layout.top⟩ s.mem stk 8)
    (table : readLE s.mem stk 8 = main)
    (own : GoOwned p H ⟨sp, depth, layout.top⟩ I (stk + 8) 8 s.mem)
    (size : readLE s.mem (stk + 8) 8 = word (n + 1)) (small : n + 1 < 2 ^ 31)
    (slot : Source p H ⟨sp, depth, layout.top⟩ s.mem (main + word (24 * n)) 24)
    (item : SliceAt s.mem (main + word (24 * n)) ptr len cap) :
    CheckedArrives p s fun u => Runs link (sp + word 144) g u ∧
      Stage p H layout [(stk + 8, 8)] sp g depth I start first [] 0 u.mem ∧ u.regs 0 = ptr ∧
      u.regs 3 = len ∧ u.regs 1 = cap ∧ u.regs 7 = 0 ∧ readLE u.mem (stk + 8) 8 = word n := by
  have ex := code.1
  have k := b.kept
  have text := code.now k.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_deep user code k text run 136 128 8 [(136, 8, link)]
  have count : Source p H ⟨sp, depth, layout.top⟩ s.mem (stk + 8) 8 := .owned own
  have base : readLE _ stk 8 = main := (k.word header).trans table
  have len' : readLE _ (stk + 8) 8 = word (n + 1) := (k.word count).trans size
  have one : ((word n).truncate 32).toInt = n := by
    rw [word, BitVec.truncate, BitVec.setWidth_ofNat_of_le (by decide), ← BitVec.ofInt_natCast,
      BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)]
  have same : ∀ x : BitVec 32, (x.zeroExtend 64).truncate 32 = x := fun x => by simp
  have prev : word (n + 1) + -1 = word n := word_pred (Nat.succ_pos n)
  simp only [at_, index]
  refine ⟨by simpa using (user.read header.1).field 0 1 (by decide), ?_⟩
  rw [ite_eq_right (by decide)]
  go_step text run [len', prev, same, one, at_, index]
  refine ⟨user.read own.read, ?_⟩
  rw [ite_eq_left (by simp)]
  have none : ∀ x : Word, x - ((0 : Word).truncate 32).signExtend 64 = x := fun x => by simp
  go_step text run [index, none, prev]
  rw [ite_eq_right (above_words (Nat.lt_succ_self n) (by omega))]
  have base' : sp + (word 128 + -128) = sp := by simp [word]
  go_step text run [base, base', at_, top_slot n, ← BitVec.add_assoc]
  have part (off : Nat) (fits : off + 8 ≤ 24) := (slot.1.field off 8 fits)
  refine ⟨user.read header.1, user.read (by simpa using part 0 (by decide)),
    user.read (part 8 (by decide)),
    user.read (part 16 (by decide)), ?_⟩
  have field (off : Nat) (fits : off + 8 ≤ 24) := k.load slot off 8 fits
  have first' := (field 0 (by decide)).trans item.1
  rw [show main + word (24 * n) + BitVec.ofNat 64 0 = _ from BitVec.add_zero _] at first'
  have second : readLE _ (main + word (24 * n) + 8) 8 = len :=
    (field 8 (by decide)).trans item.2.1
  have third : readLE _ (main + word (24 * n) + 16) 8 = cap :=
    (field 16 (by decide)).trans item.2.2
  rw [first', second, third]
  go_step text run [prev, at_]
  have b := b.turn k
  refine b.store user code (own.after k.effect.grown) (.head _) 0 8 (BitVec.add_zero _).symm
    (by decide) fun q eq b _ text => ?_
  have k := b.kept
  have link' : readLE q (sp + 136#64) 8 = link := k.holds (136, 8, link) (by field_mem)
  go_step text run []
  have up : sp - -128 = sp + 128 := by bv_decide
  go_step text run [up, BitVec.add_assoc, link']
  refine ⟨k.get user 128 8 (by decide), k.get user 136 8 (by decide), canonical,
    ⟨rfl, rfl, run.thread, run.low, run.high⟩,
    b.forget (fun _ mem => absurd mem List.not_mem_nil), ?_⟩
  rw [eq]
  exact Scan.read_eight _ _ _

/-- Every run with the index zero removes the top item. -/
theorem pop_run (enter : GoEnter p H depth 24 here btcdAMD64NipN I start s)
    (code : Linked p I start (here, btcdAMD64NipN)) (user : Canonical p) (deep : 136 ≤ depth)
    (at_ : s.regs 0 = stk) (index : s.regs 3 = 0)
    (header : Source p H ⟨s.regs 4, depth, 24⟩ s.mem stk 8) (table : readLE s.mem stk 8 = main)
    (own : GoOwned p H ⟨s.regs 4, depth, 24⟩ I (stk + 8) 8 s.mem)
    (size : readLE s.mem (stk + 8) 8 = word (n + 1)) (small : n + 1 < 2 ^ 31)
    (slot : Source p H ⟨s.regs 4, depth, 24⟩ s.mem (main + word (24 * n)) 24)
    (item : SliceAt s.mem (main + word (24 * n)) ptr len cap) :
    CheckedArrives p s fun t => Back s t ∧ t.regs 0 = ptr ∧ t.regs 3 = len ∧ t.regs 1 = cap ∧
      t.regs 7 = 0 ∧ readLE t.mem (stk + 8) 8 = word n ∧
      GoEffect p writerAssert H (s.regs 4) [(stk + 8, 8), (s.regs 4 + 8, 16)] 0 s.mem t.mem := by
  obtain ⟨sp, down, run, b, close⟩ := Stage.place (L := layout) (d := depth - 136)
    (rs := [(stk + 8, 8)]) enter (show 136 + (depth - 136) ≤ depth by omega) (by decide)
  have held := enter.frame.held
  have fits : layout.top ≤ 136 + 24 := by decide
  subst down
  refine arrives_mono (load b code user enter.canonical run at_ index
    (header.callee (k := 136) held (by dsimp only; omega) fits) table
    (own.callee (k := 136) enter.frame (by dsimp only; omega) fits) size small
    (slot.callee (k := 136) held (by dsimp only; omega) fits) item)
    fun t ⟨run, b, t0, t3, t1, t7, value⟩ => ?_
  have ⟨back, effect⟩ := close b run
  exact ⟨back, t0, t3, t1, t7, value, effect⟩

end BtcLean.Impl.ISA.X86.Pop
