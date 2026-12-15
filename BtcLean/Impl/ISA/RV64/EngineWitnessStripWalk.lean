import BtcLean.Impl.ISA.RV64.EngineWitnessStripResume

/-!
  # A finite checked RV64 separator traversal

  Checked claims:
  * Each successful call publishes the exact token and advances by
    its encoded size. The next entry starts at that absolute offset.
  * Only the final offset uses the stopped return.
  * The linked filter returns the same slice after that finite trace.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {i pos : Nat} {sig h bytes code : List UInt8} {signature key : Script.Token}
  {body : TxBody} {input : TxIn} {method : UInt8} {m heap : Memory}
  {j s t u v a b c : State} {ptr : Word}

/-- A traversal records the actual published fields and the checked
return or continuation selected at each instruction-level token call. -/
inductive StripTrace (ptr : Word) (code : List UInt8) : Nat → State → State → Type where
  /-- The final offset reaches the stopped path and returns the input. -/
  | done {s t u : State} (call : StripAt ptr code code.length s)
      (answer : StripReply ptr code s t 0) (exit : StripReturned ptr code t u) :
      StripTrace ptr code code.length s u
  /-- The published nonseparator token determines the next exact cursor. -/
  | next {pos : Nat} {s t u v : State} {tok : Script.Token} {rest : List UInt8}
      (call : StripAt ptr code pos s) (lt : pos < code.length)
      (read : Script.Token.read code[pos] (code.drop (pos + 1)) = some (tok, rest))
      (skip : tok.opcode ≠ 171) (width : code.length - rest.length = pos + tok.byteSize)
      (answer : StripReply ptr code s t 1)
      (published : Published s.mem t.mem stripTok ptr btcdRV64Slot btcdRV64OpcodesBase
        btcdRV64SuccessBase btcdRV64Barrier code pos 25 tok rest)
      (path : CheckedTrace permissions t u) (frame : StripFrame t.mem u.mem)
      (more : StripTrace ptr code (pos + tok.byteSize) u v) : StripTrace ptr code pos s v

/-- A finite filter trace connects the entry at this cursor to the return state. -/
def StripWalk (ptr : Word) (code : List UInt8) (pos : Nat) (s t : State) : Prop :=
  Nonempty (StripTrace ptr code pos s t)

/-- Complete separator-free parsing gives a finite traversal through
the final failed Next call and the checked filter return. -/
theorem StripAt.walk (call : StripAt ptr code pos s) (tokens : SeparatorFree code pos) :
    ∃ t, StripWalk ptr code pos s t := by
  obtain ⟨steps⟩ := tokens
  induction steps generalizing s with
  | done =>
    obtain ⟨t, answer⟩ := call.done
    obtain ⟨u, exit⟩ := answer.finish
    exact ⟨u, ⟨.done call answer exit⟩⟩
  | next lt read skip _ ih =>
    obtain ⟨t, answer, published⟩ := call.read lt read
    obtain ⟨u, path, frame, again⟩ := answer.resume published skip
    obtain ⟨v, ⟨more⟩⟩ := ih again
    have width := (tokenCursor lt read).1
    rw [width] at more
    exact ⟨v, ⟨.next call lt read skip width answer published path frame more⟩⟩

/-- Prepending an earlier checked path in the same frame preserves
the final return and all its readbacks. -/
theorem StripReturned.prepend (exit : StripReturned ptr code t u)
    (path : CheckedTrace permissions s t) (frame : StripFrame s.mem t.mem) :
    StripReturned ptr code s u :=
  ⟨Returns.prepend path exit.ret, exit.pc, exit.caller, exit.args, frame.trans exit.frame,
    exit.view⟩

private theorem trace {bit : Word} (answer : StripReply ptr code s t bit) :
    CheckedTrace permissions s t := by
  obtain ⟨_, _, path, _, last, rfl⟩ := answer.ret
  exact path.tail last

/-- Every recorded iteration belongs to one checked run through the
actual filter return, with the same original pointer, length and capacity. -/
theorem StripWalk.returned (path : StripWalk ptr code pos s t) :
    StripReturned ptr code s t := by
  obtain ⟨steps⟩ := path
  induction steps with
  | done _ answer exit => exact exit.prepend (trace answer) answer.frame
  | next _ _ _ _ _ answer _ step frame _ ih =>
    exact (ih.prepend step frame).prepend (trace answer) answer.frame

/-- The caller reads the complete original program from the result registers. -/
theorem StripReturned.readback (exit : StripReturned ptr code s t) :
    ShaReply.argument t.mem (t.regs 10) (t.regs 11) = code := by
  rw [exit.args.1]
  exact ShaReply.reads exit.args.2.1 (exit.view.size.2.trans_lt (by decide)) exit.view.contents

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
