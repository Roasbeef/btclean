import BtcLean.Impl.ISA.LegacyImages
import BtcLean.Impl.ISA.SpendImages
import BtcLean.Impl.ISA.TokenizerImages
import BtcLean.Impl.ISA.X86.ExecuteEntry
import BtcLean.Impl.ISA.X86.GoBlocks
import BtcLean.Impl.ISA.X86.GoInputs

/-!
  # The frame of shallowCopyTx on x86-64

  btcd copies the transaction before it edits it for the legacy signature
  hash. The routine allocates two tables of pointers and two arrays of
  records, and it builds the header of the copy in its frame.

  Checked claims:
  * The four allocations have the numbers of inputs and outputs of the
    transaction.
  * The local header holds the version, both tables with their lengths, and
    the lock time.
-/

namespace BtcLean.Impl.ISA.X86.Clone

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

/-- The linked address of the routine. -/
abbrev here : Word := btcdAMD64ShallowCopyTxBase

/-- The frame of the routine and the argument slot that it writes. -/
abbrev layout : Layout := ⟨232, 8⟩

/-- The return address and the transaction. -/
abbrev args (link tx : Word) : Fields := [(232, 8, link), (240, 8, tx)]

variable {p : Permissions} {H : GoHeap} {sp g link tx ins outs row : Word}
  {depth numIn numOut cost : Nat} {I : Word → Prop} {start mem : Memory} {s : State}

private theorem prologue (h : Kept p H layout sp g depth I start mem [(232, 8, link)] 0 s.mem)
    (code : Linked p I start (here, btcdAMD64ShallowCopyTx)) (user : Canonical p)
    (run : Runs here (sp + word 232) g s) (ptr : s.regs 0 = tx) :
    CheckedArrives p s fun u => Runs (here + 34) sp g u ∧ u.regs 0 = tx ∧
      Kept p H layout sp g depth I start mem (args link tx) 0 u.mem := by
  have ex := code.1
  have text := code.now h.frame
  have guard := h.guard (k := 232) (by decide)
  dsimp only at text ex
  refine from_pc run.pc ?_
  x86_block text
  simp only [zero_add_word, run.stack, run.thread]
  refine ⟨user.read h.frame.guard.2.1, ?_⟩
  have low : (readLE s.mem (g + 16) 8).toNat < (sp + word 232 + -104).toNat := by
    have := h.guard (k := 128) (by decide)
    rw [show sp + word 232 + -104 = sp + word 128 by rw [word, word]; bv_decide]
    omega
  erw [ite_eq_right (Execute.above low)]
  x86_block text
  have bp : sp + word 232 - 8 = sp + word 224 := by rw [word, word]; bv_decide
  have down : sp + word 224 - 224 = sp := by rw [word]; bv_decide
  simp only [run.stack, bp]
  refine h.put user code 224 8 (of_decide_eq_true rfl) (by decide) (read_word _ _)
    fun q0 h text => ?_
  x86_block text
  simp only [zero_add_word, down, ptr]
  refine h.put user code 240 8 (of_decide_eq_true rfl) (by decide) (read_word _ _)
    fun q0 h text => ?_
  go_forget h (args link tx)
  exact ⟨by dsimp only; decide, _, .refl,
    ⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, ptr, h⟩

/-- The routine clears its result area and asks for the table of inputs. -/
theorem first (h : Kept p H layout sp g depth I start mem [(232, 8, link)] 0 s.mem)
    (code : Linked p I start (here, btcdAMD64ShallowCopyTx)) (user : Canonical p)
    (deep : 8 ≤ depth) (run : Runs here (sp + word 232) g s) (ptr : s.regs 0 = tx)
    (head : Source p H ⟨sp, depth, layout.top⟩ mem tx 64)
    (many : readLE mem (tx + 16) 8 = word numIn) :
    CheckedArrives p s fun u => ∃ q,
      Kept p H layout sp g depth I start mem ((56, 8, word numIn) :: args link tx) 0 q ∧
      Enters btcdAMD64MakeSliceBase (here + 82) sp g q u ∧
      u.regs 0 = btcdAMD64TxInPointerTypeBase ∧ u.regs 3 = word numIn ∧
      u.regs 1 = word numIn := by
  refine arrives_bind (prologue h code user run ptr) fun t ⟨run, ptr, h⟩ => ?_
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_wipe user code h text run 64 72 []
  go_wipe user code h text run 80 88 []
  go_wipe user code h text run 96 104 []
  go_wipe user code h text run 112 120 []
  have n1 : readLE _ (tx + 16) 8 = word numIn := (h.load head 16 8 (by decide)).trans many
  go_step text run [ptr, n1]
  refine ⟨user.read (head.1.field 16 8 (by decide)), ?_⟩
  go_put user code h text 56 8 (word numIn) rfl
  go_step text run []
  exact ⟨h.below user deep, by dsimp only; decide, _, .refl, _, h,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩,
    (by decide : here + 2425088#64 = btcdAMD64TxInPointerTypeBase), rfl, rfl⟩

/-- The routine asks for the table of outputs. -/
theorem second (h : Kept p H layout sp g depth I start mem
      ((56, 8, word numIn) :: args link tx) cost s.mem)
    (code : Linked p I start (here, btcdAMD64ShallowCopyTx)) (user : Canonical p)
    (deep : 8 ≤ depth) (run : Runs (here + 82) sp g s) (table : s.regs 0 = ins)
    (head : Source p H ⟨sp, depth, layout.top⟩ mem tx 64)
    (many : readLE mem (tx + 40) 8 = word numOut) :
    CheckedArrives p s fun u => ∃ q,
      Kept p H layout sp g depth I start mem
        ((48, 8, word numOut) :: (216, 8, ins) :: (56, 8, word numIn) :: args link tx) cost q ∧
      Enters btcdAMD64MakeSliceBase (here + 122) sp g q u ∧
      u.regs 0 = btcdAMD64TxOutPointerTypeBase ∧ u.regs 3 = word numOut ∧
      u.regs 1 = word numOut := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_store user code h text run 216 8 ins table
  have txAt : readLE _ (sp + 240) 8 = tx := h.holds (240, 8, _) (by field_mem)
  have n1 : readLE _ (tx + 40) 8 = word numOut := (h.load head 40 8 (by decide)).trans many
  go_step text run [txAt, n1]
  refine ⟨h.get user 240 8 (by decide), user.read (head.1.field 40 8 (by decide)), ?_⟩
  go_put user code h text 48 8 (word numOut) rfl
  go_step text run []
  exact ⟨h.below user deep, by dsimp only; decide, _, .refl, _, h,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩,
    (by decide : here + 2425184#64 = btcdAMD64TxOutPointerTypeBase), rfl, rfl⟩

/-- The header of the copy in the frame. -/
abbrev header (ins outs : Word) (numIn numOut : Nat) (version time : BitVec 32) : Fields :=
  [(128, 4, version.zeroExtend 64), (136, 8, ins), (144, 8, word numIn), (152, 8, word numIn),
    (160, 8, outs), (168, 8, word numOut), (176, 8, word numOut), (184, 4, time.zeroExtend 64)]

/-- The routine builds the first half of the header. -/
private theorem version_ {version : BitVec 32} (h : Kept p H layout sp g depth I start mem
      ((48, 8, word numOut) :: (216, 8, ins) :: (56, 8, word numIn) :: args link tx) cost s.mem)
    (code : Linked p I start (here, btcdAMD64ShallowCopyTx)) (user : Canonical p)
    (run : Runs (here + 122) sp g s) (table : s.regs 0 = outs)
    (head : Source p H ⟨sp, depth, layout.top⟩ mem tx 64)
    (first : readLE mem tx 4 = version.zeroExtend 64) :
    CheckedArrives p s fun u => Runs (here + 203) sp g u ∧ u.regs 0 = outs ∧ u.regs 2 = tx ∧
      Kept p H layout sp g depth I start mem
        ((128, 4, version.zeroExtend 64) :: (136, 8, ins) :: (144, 8, word numIn) ::
          (152, 8, word numIn) :: (48, 8, word numOut) :: args link tx) cost u.mem := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_wipe user code h text run 128 136 []
  go_wipe user code h text run 144 152 []
  go_wipe user code h text run 160 168 []
  go_wipe user code h text run 176 184 []
  have v1 := h.load head 0 4 (by decide)
  rw [BitVec.add_zero] at v1
  replace v1 := v1.trans first
  go_step text run [known% h 240 8 tx, v1, low_half]
  refine ⟨h.get user 240 8 (by decide),
    user.read (by simpa using head.1.field 0 4 (by decide)), ?_⟩
  go_half user code h text 128 version
  go_step text run [known% h 216 8 ins]
  refine ⟨h.get user 216 8 (by decide), ?_⟩
  go_put user code h text 136 8 ins rfl
  go_step text run [known% h 56 8 (word numIn)]
  refine ⟨h.get user 56 8 (by decide), ?_⟩
  go_put user code h text 144 8 (word numIn) rfl
  go_store user code h text run 152 8 (word numIn) rfl
  go_forget h ((128, 4, version.zeroExtend 64) :: (136, 8, ins) :: (144, 8, word numIn) ::
    (152, 8, word numIn) :: (48, 8, word numOut) :: args link tx)
  exact ⟨by dsimp only; decide, _, .refl,
    ⟨by dsimp only; decide, run.stack, run.thread, run.low, run.high⟩, table, rfl, h⟩

/-- The routine builds the header and asks for the input records. -/
theorem third {version time : BitVec 32} (h : Kept p H layout sp g depth I start mem
      ((48, 8, word numOut) :: (216, 8, ins) :: (56, 8, word numIn) :: args link tx) cost s.mem)
    (code : Linked p I start (here, btcdAMD64ShallowCopyTx)) (user : Canonical p)
    (deep : 8 ≤ depth) (run : Runs (here + 122) sp g s) (table : s.regs 0 = outs)
    (head : Source p H ⟨sp, depth, layout.top⟩ mem tx 64)
    (many : readLE mem (tx + 16) 8 = word numIn)
    (first : readLE mem tx 4 = version.zeroExtend 64)
    (last : readLE mem (tx + 56) 4 = time.zeroExtend 64) :
    CheckedArrives p s fun u => ∃ q,
      Kept p H layout sp g depth I start mem
        ((32, 8, word numIn) :: header ins outs numIn numOut version time ++ args link tx) cost q ∧
      Enters btcdAMD64MakeSliceBase (here + 266) sp g q u ∧
      u.regs 0 = btcdAMD64TxInTypeBase ∧ u.regs 3 = word numIn ∧ u.regs 1 = word numIn := by
  refine arrives_bind (version_ h code user run table head first) fun t ⟨run, table, txAt, h⟩ => ?_
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_store user code h text run 160 8 outs table
  go_step text run [known% h 48 8 (word numOut)]
  refine ⟨h.get user 48 8 (by decide), ?_⟩
  go_put user code h text 168 8 (word numOut) rfl
  go_store user code h text run 176 8 (word numOut) rfl
  have v2 : readLE _ (tx + 56) 4 = _ := (h.load head 56 4 (by decide)).trans last
  go_step text run [txAt, v2, low_half]
  refine ⟨user.read (head.1.field 56 4 (by decide)), ?_⟩
  go_half user code h text 184 time
  have v3 : readLE _ (tx + 16) 8 = _ := (h.load head 16 8 (by decide)).trans many
  go_step text run [txAt, v3]
  refine ⟨user.read (head.1.field 16 8 (by decide)), ?_⟩
  go_put user code h text 32 8 (word numIn) rfl
  go_forget h ((32, 8, word numIn) :: header ins outs numIn numOut version time ++ args link tx)
  go_step text run []
  exact ⟨h.below user deep, by dsimp only; decide, _, .refl, _, h,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩,
    (by decide : here + 2890272#64 = btcdAMD64TxInTypeBase), rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Clone
