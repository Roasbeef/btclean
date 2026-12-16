import SailExecuteKeyRipemdWitness
import BtcLean.Impl.ISA.RV64.EngineWitnessEqualDispatch

/-!
  # The RV64 locking script after HASH160

  Use the construction already paired at the selected handler. Keep
  the code and allocator permissions under the same fetch restriction
  when the interpreter advances again.

  Checked claims:
  * The selected handler supplies the parser, dispatch stack and
    certified images for every preserved interpreter state.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open EngineWitness (old live respond Segment)
open EngineWitness.Split (regs)
open PushFixture (ram)
open Spend (PushSequence keyHashLength)
open Execute (dispatchBase Images DispatchStack)
open Core.Heap (Preserved)
open NewEngine (Setup ParserImage ParseInput)

set_option maxRecDepth 65536

variable {m : Memory} {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}
  {q : State}

/-- The constructor return and live code needed to execute the rest
of the locking script under the paired instruction policy. -/
structure Locking (m : Memory) (i : Nat) (sig h : List UInt8) : Prop where
  /-- The original narrowed constructor reached its caller. -/
  built : ∃ s, NewEngine.Returned policy live respond old (EngineWitness.window 0)
    (EngineWitness.window 1) (EngineWitness.window 2) (EngineWitness.window 3)
    (regs i (Script.payToPubKeyHashScript h)) m 0xc000 (word sig.length) (word sig.length) s
  /-- The constructor layout supplies the stack permissions. -/
  env : Setup policy live old m
  /-- The execution loop and Step are executable. -/
  images : Images policy live old m
  /-- The original tokenizer image stays mapped. -/
  parser : ParserImage policy live m old 0x6000
  /-- The locking bytes occupy the fixed 25-byte slice. -/
  context : ParseInput policy live m old 0x6000 0x9000 (word 25)
    (Script.payToPubKeyHashScript h)
  /-- The opcode method is executable. -/
  code : NewEngine.Loaded live old m btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode
    (TextAccess policy btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size)
  /-- The dispatch method is executable. -/
  dispatch : NewEngine.Loaded live old m btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode
    (TextAccess policy btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size)
  /-- The opcode table is readable. -/
  table : Span policy.readable btcdRV64OpcodesBase (256 * 32)
  /-- The dispatch stack is available. -/
  frame : DispatchStack policy live old (EngineWitness.window 0) (EngineWitness.window 2)
  /-- The main backing array is disjoint from the dispatch stack. -/
  array : DisjointRead (dispatchBase old) 472 (EngineWitness.window 2) (24 * 1003)
  /-- A preserved heap retains the whole decoding certificate. -/
  loaded : ∀ {heap}, Preserved live old 296 m heap → Loaded ram DupImages heap

/-- The paired handler retains its constructor path and supplies
the images, stack access and parser for the locking script. -/
theorem Paired.locking (path : Paired m i sig h signature key q)
    (valid : i < count) (fit : count ≤ 2 ^ 21)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20)
    (ok : Segment.Installed m
      (EngineWitness.DigestLayout.parts i count sig (Script.payToPubKeyHashScript h))) :
    Locking m i sig h := by
  obtain ⟨s, _, _, built, _⟩ := path
  obtain ⟨_, env, _, _, _, _, _, parser, _, ctx, _, support, _, _, _,
    images, code, dispatch, table, drop, checks, _, calls⟩ := machine valid fit unlock size ok
  obtain ⟨_, stackFrame, array, _⟩ := calls _ _ _ _ s (execute_returned built.1)
  have lock : ParseInput ram live m old 0x6000 0x9000 (word 25)
      (Script.payToPubKeyHashScript h) := by
    rw [← keyHashLength size]
    exact ctx
  refine ⟨⟨s, dup_extends.returned built.1⟩, dup_extends.setup env,
    dup_extends.images images, dup_extends.parser parser, dup_extends.input lock,
    ⟨code.1, dup_extends.member .opcode code.2.1, code.2.2⟩,
    ⟨dispatch.1, dup_extends.member .dispatch dispatch.2.1, dispatch.2.2⟩,
    table, dup_extends.dispatch stackFrame, array, ?_⟩
  intro heap kept
  have text := return_text env support parser images code dispatch drop checks kept
  exact (dup_loaded text (helper ok) kept).1

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.Paired.locking

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
