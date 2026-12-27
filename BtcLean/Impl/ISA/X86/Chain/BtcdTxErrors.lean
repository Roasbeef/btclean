import BtcLean.Impl.ISA.BlockImages.BtcdSanityAMD64
import BtcLean.Impl.ISA.X86.Chain.Go.Globals
import BtcLean.Impl.ISA.X86.Chain.Go.Midway
import BtcLean.Impl.ISA.X86.Chain.Go.RuleVerdict
import BtcLean.Impl.ISA.X86.Chain.Go.Tactic

/-!
  # The errors of CheckTransactionSanity in btcd on x86-64

  The function formats a message for each failed check, copies a RuleError to
  the heap and returns it. Each theorem here is about the code of one error.

  Checked claims:
  * Each of these pieces of code returns a RuleError.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Given Now)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

/-- The code at `at_` returns a RuleError from CheckTransactionSanity. The
function was entered in the state `s`. -/
def TxError (G : Program) (S : Given) (s : State) (cost : Nat) (at_ : Word) : Prop :=
  ∀ {q : Nat → Word} {g : Flags} {heap : Memory}, Linked G.p BtcdSanityAMD64.image heap →
    Now G.base S ⟨s.regs 4, [(s.regs 4 + 8#64, 8)], cost, s.mem⟩
      (s.regs 4 + 18446744073709551024#64) G.deep
      [(s.regs 4 + 18446744073709551024#64, 592), (s.regs 4 + 8#64, 8)]
      [(s.regs 4 + 18446744073709551024#64, 592), (s.regs 4 + 8#64, 8), (s.regs 4, 8)] []
      (3 * G.fee) heap →
    Midway G 584 s.regs s.mem q heap →
    Leads G.p G.lib ⟨at_, q, g, heap, s.fsBase⟩
      (Returned G ⟨btcdAMD64TxSanityBase, s.regs, s.flags, s.mem, s.fsBase⟩
        [(s.regs 4 + 8#64, 8)] cost fun q _ => q 0 = ruleErrorTable)

/-- Settle a condition on the arguments of `Sprintf`. All of them are numbers
of eight bytes. -/
macro (name := xgoPrintsTactic) "xgo_prints" : tactic => `(tactic| first
  | (simp only [Nat.reduceMul]; region; done)
  | (intro i lt
     interval_cases i <;>
       simp only [readMemory, Nat.reduceMul, Nat.reduceAdd, BitVec.add_assoc, addLiterals,
         BitVec.add_zero] <;>
       exact .number _ 8 (by decide) (by region) (by region)))

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory} {cost e : Nat} {f : Flags}
  {fs pc : Word}

set_option maxRecDepth 65536 in
/-- The transaction has no inputs. -/
theorem txError_noInputs (rt : Runtime G) (gl : Globals G S)
    (ready : Ready G S r m [(r 4 + 8#64, 8)] [] (G.deep + 592) cost) :
    TxError G S ⟨pc, r, f, m, fs⟩ cost 0x7c19e7#64 := by
  intro q g heap code now mid
  dsimp only at now mid ⊢
  have type : Within S.I (0xa42ba0#64, 48) := gl.ruleError.own
  have size : readLE S.start 0xa42ba0#64 8 = 24#64 := gl.ruleError.read 0 8 24 (by decide)
  xgo_resume 584
  xgo_run
  xgo_call rt.convT _ _ _ _ _ 24 8 with v heap ⟨new, _, _⟩
  xgo_run
  xgo_return

set_option maxRecDepth 65536 in
/-- The transaction has no outputs. -/
theorem txError_noOutputs (rt : Runtime G) (gl : Globals G S)
    (ready : Ready G S r m [(r 4 + 8#64, 8)] [] (G.deep + 592) cost) :
    TxError G S ⟨pc, r, f, m, fs⟩ cost 0x7c1999#64 := by
  intro q g heap code now mid
  dsimp only at now mid ⊢
  have type : Within S.I (0xa42ba0#64, 48) := gl.ruleError.own
  have size : readLE S.start 0xa42ba0#64 8 = 24#64 := gl.ruleError.read 0 8 24 (by decide)
  xgo_resume 584
  xgo_run
  xgo_call rt.convT _ _ _ _ _ 24 8 with v heap ⟨new, _, _⟩
  xgo_run
  xgo_return

set_option maxRecDepth 65536 in
/-- The transaction is too big. -/
theorem txError_size (rt : Runtime G) (gl : Globals G S)
    (ready : Ready G S r m [(r 4 + 8#64, 8)] [] (G.deep + 592) cost) :
    TxError G S ⟨pc, r, f, m, fs⟩ cost 0x7c18f1#64 := by
  intro q g heap code now mid
  dsimp only at now mid ⊢
  have type : Within S.I (0xa42ba0#64, 48) := gl.ruleError.own
  have size : readLE S.start 0xa42ba0#64 8 = 24#64 := gl.ruleError.read 0 8 24 (by decide)
  have limits : Within S.I (0xaf8000#64, 1024) := gl.limits
  have limits' : Shown (reads G.p) 8 (0xaf8000#64, 1024) := gl.limitsShown
  replace now := now.input limits
  xgo_resume 584
  xgo_run
  xgo_call rt.convT64 with u heap ⟨some, held, unseen, box, value⟩
  xgo_run
  xgo_call rt.sprintf _ _ _ _ _ [(u 0, 8), (0xaf8000#64, 1024)] 2 with v heap ⟨short, text, own⟩
  · xgo_prints
  · xgo_prints
  xgo_run
  xgo_call rt.convT _ _ _ _ _ 24 8 with v heap ⟨new, _, _⟩
  xgo_run
  xgo_return

set_option maxRecDepth 65536 in
/-- An output has a negative value. -/
theorem txError_negative (rt : Runtime G) (gl : Globals G S)
    (ready : Ready G S r m [(r 4 + 8#64, 8)] [] (G.deep + 592) cost) :
    TxError G S ⟨pc, r, f, m, fs⟩ cost 0x7c1c68#64 := by
  intro q g heap code now mid
  dsimp only at now mid ⊢
  have type : Within S.I (0xa42ba0#64, 48) := gl.ruleError.own
  have size : readLE S.start 0xa42ba0#64 8 = 24#64 := gl.ruleError.read 0 8 24 (by decide)
  xgo_resume 584
  xgo_run
  xgo_call rt.convT64 with u heap ⟨some, held, unseen, box, value⟩
  xgo_run
  xgo_call rt.sprintf _ _ _ _ _ [(u 0, 8)] 1 with v heap ⟨short, text, own⟩
  · xgo_prints
  · xgo_prints
  xgo_run
  xgo_call rt.convT _ _ _ _ _ 24 8 with v heap ⟨new, _, _⟩
  xgo_run
  xgo_return

set_option maxRecDepth 65536 in
/-- The value of an output is too large. -/
theorem txError_value (rt : Runtime G) (gl : Globals G S)
    (ready : Ready G S r m [(r 4 + 8#64, 8)] [] (G.deep + 592) cost) :
    TxError G S ⟨pc, r, f, m, fs⟩ cost 0x7c1bb1#64 := by
  intro q g heap code now mid
  dsimp only at now mid ⊢
  have type : Within S.I (0xa42ba0#64, 48) := gl.ruleError.own
  have size : readLE S.start 0xa42ba0#64 8 = 24#64 := gl.ruleError.read 0 8 24 (by decide)
  have limits : Within S.I (0xaf8000#64, 1024) := gl.limits
  have limits' : Shown (reads G.p) 8 (0xaf8000#64, 1024) := gl.limitsShown
  replace now := now.input limits
  xgo_resume 584
  xgo_run
  xgo_call rt.convT64 with u heap ⟨some, held, unseen, box, value⟩
  xgo_run
  xgo_call rt.sprintf _ _ _ _ _ [(u 0, 8), (0xaf8000#64, 1024)] 2 with v heap ⟨short, text, own⟩
  · xgo_prints
  · xgo_prints
  xgo_run
  xgo_call rt.convT _ _ _ _ _ 24 8 with v heap ⟨new, _, _⟩
  xgo_run
  xgo_return

set_option maxRecDepth 65536 in
/-- The sum of the values overflows. -/
theorem txError_overflow (rt : Runtime G) (gl : Globals G S)
    (ready : Ready G S r m [(r 4 + 8#64, 8)] [] (G.deep + 592) cost) :
    TxError G S ⟨pc, r, f, m, fs⟩ cost 0x7c1b2f#64 := by
  intro q g heap code now mid
  dsimp only at now mid ⊢
  have type : Within S.I (0xa42ba0#64, 48) := gl.ruleError.own
  have size : readLE S.start 0xa42ba0#64 8 = 24#64 := gl.ruleError.read 0 8 24 (by decide)
  have limits : Within S.I (0xaf8000#64, 1024) := gl.limits
  have limits' : Shown (reads G.p) 8 (0xaf8000#64, 1024) := gl.limitsShown
  replace now := now.input limits
  xgo_resume 584
  xgo_run
  xgo_call rt.sprintf _ _ _ _ _ [(0xaf8000#64, 1024)] 1 with v heap ⟨short, text, own⟩
  · xgo_prints
  · xgo_prints
  xgo_run
  xgo_call rt.convT _ _ _ _ _ 24 8 with v heap ⟨new, _, _⟩
  xgo_run
  xgo_return

set_option maxRecDepth 65536 in
/-- The sum of the values is too large. -/
theorem txError_sum (rt : Runtime G) (gl : Globals G S)
    (ready : Ready G S r m [(r 4 + 8#64, 8)] [] (G.deep + 592) cost) :
    TxError G S ⟨pc, r, f, m, fs⟩ cost 0x7c1a7d#64 := by
  intro q g heap code now mid
  dsimp only at now mid ⊢
  have type : Within S.I (0xa42ba0#64, 48) := gl.ruleError.own
  have size : readLE S.start 0xa42ba0#64 8 = 24#64 := gl.ruleError.read 0 8 24 (by decide)
  have limits : Within S.I (0xaf8000#64, 1024) := gl.limits
  have limits' : Shown (reads G.p) 8 (0xaf8000#64, 1024) := gl.limitsShown
  replace now := now.input limits
  xgo_resume 584
  xgo_run
  xgo_call rt.convT64 with u heap ⟨some, held, unseen, box, value⟩
  xgo_run
  xgo_call rt.sprintf _ _ _ _ _ [(u 0, 8), (0xaf8000#64, 1024)] 2 with v heap ⟨short, text, own⟩
  · xgo_prints
  · xgo_prints
  xgo_run
  xgo_call rt.convT _ _ _ _ _ 24 8 with v heap ⟨new, _, _⟩
  xgo_run
  xgo_return

set_option maxRecDepth 65536 in
/-- Two inputs spend the same output. -/
theorem txError_double (rt : Runtime G) (gl : Globals G S)
    (ready : Ready G S r m [(r 4 + 8#64, 8)] [] (G.deep + 592) cost) :
    TxError G S ⟨pc, r, f, m, fs⟩ cost 0x7c1dfd#64 := by
  intro q g heap code now mid
  dsimp only at now mid ⊢
  have type : Within S.I (0xa42ba0#64, 48) := gl.ruleError.own
  have size : readLE S.start 0xa42ba0#64 8 = 24#64 := gl.ruleError.read 0 8 24 (by decide)
  xgo_resume 584
  xgo_run
  xgo_call rt.convT _ _ _ _ _ 24 8 with v heap ⟨new, _, _⟩
  xgo_run
  xgo_return

set_option maxRecDepth 65536 in
/-- The script of a coinbase transaction has a wrong length. -/
theorem txError_script (rt : Runtime G) (gl : Globals G S)
    (ready : Ready G S r m [(r 4 + 8#64, 8)] [] (G.deep + 592) cost) :
    TxError G S ⟨pc, r, f, m, fs⟩ cost 0x7c1eeb#64 := by
  intro q g heap code now mid
  dsimp only at now mid ⊢
  have type : Within S.I (0xa42ba0#64, 48) := gl.ruleError.own
  have size : readLE S.start 0xa42ba0#64 8 = 24#64 := gl.ruleError.read 0 8 24 (by decide)
  have numbers : Within S.I (0xaf5e00#64, 2048) := gl.numbers
  have numbers' : Shown (reads G.p) 8 (0xaf5e00#64, 2048) := gl.numbersShown
  replace now := now.input numbers
  xgo_resume 584
  xgo_run
  xgo_call rt.convT64 with u heap ⟨some, held, unseen, box, value⟩
  xgo_run
  xgo_call rt.sprintf _ _ _ _ _ [(u 0, 8), (0xaf5e00#64, 2048)] 3 with v heap ⟨short, text, own⟩
  · xgo_prints
  · xgo_prints
  xgo_run
  xgo_call rt.convT _ _ _ _ _ 24 8 with v heap ⟨new, _, _⟩
  xgo_run
  xgo_return

set_option maxRecDepth 65536 in
/-- An input of another transaction refers to no output. -/
theorem txError_null (rt : Runtime G) (gl : Globals G S)
    (ready : Ready G S r m [(r 4 + 8#64, 8)] [] (G.deep + 592) cost) :
    TxError G S ⟨pc, r, f, m, fs⟩ cost 0x7c2015#64 := by
  intro q g heap code now mid
  dsimp only at now mid ⊢
  have type : Within S.I (0xa42ba0#64, 48) := gl.ruleError.own
  have size : readLE S.start 0xa42ba0#64 8 = 24#64 := gl.ruleError.read 0 8 24 (by decide)
  xgo_resume 584
  xgo_run
  xgo_call rt.convT _ _ _ _ _ 24 8 with v heap ⟨new, _, _⟩
  xgo_run
  xgo_return

end BtcLean.Impl.ISA.X86.Chain
