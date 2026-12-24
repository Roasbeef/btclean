import BtcLean.Impl.ISA.X86.EngineWitnessZeroKeyParserRoute
import BtcLean.Impl.ISA.X86.EngineWitnessZeroKeyTerminal

/-!
  # An empty public key returns a false x86-64 Script result

  The zero-length key fails the public-key parser. Its error reaches
  the original verifier and CHECKSIG caller. The nonnil tag selects
  the classified parse error and the measured return from Execute.

  Checked claims:
  * The epilogue returns ErrEvalFalse and restores the caller's registers.
  * Every scratch choice gives the same false verdict at Execute's
    caller, with an explicit trace of the parser and classification.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory)
open Spend SpendImages Tokenizer
open RV64.EngineWitness (Segment live old window separate)
open X86.NewEngine X86.Execute
open KeyHash

set_option maxRecDepth 65536

variable {i count : Nat} {signature key : Script.Token} {method op : UInt8}
  {m left right : Memory} {s z a t p u w y b d q r : State} {flags : Script.Flags}
  {sig pk hash : List UInt8}

/-- The actual key parser, verifier return, error classification and
final Execute return share the same engine and scratch choices. -/
def EmptyKeyParserReturn (m : Memory) (flags : Script.Flags) (i : Nat)
    (sig hash : List UInt8) (signature : Script.Token) (op method : UInt8) (a p v : State)
    (scratch allocation assignment : Memory) (out : State) : Prop :=
  ∃ reply u w y b d q r j c x e f last,
    EmptyKeyParserExit m flags i signature op method p v scratch reply u ∧
    ParserResult m flags i signature ⟨op, []⟩ method p u w ∧
    VerifierSelected p w y ∧
    VerifierResult m flags i signature ⟨op, []⟩ method p y b d ∧
    HandlerRoute m flags i signature ⟨op, []⟩ method p d q r ∧
    q.regs 7 ≠ 0 ∧ IssueCall q r ∧ FreshIssue allocation r j ∧
    ClassifyCall j c ∧ ClassAnswer assignment c x ∧ Skipped signature x e ∧
    SigStep m i sig hash a e f last
      (registers flags i (Script.payToPubKeyHashScript hash)) (btcdFlagArgument flags) ∧
    ParseErrorObserved m last out false

/-- The linked empty-key parser rejects the key. Its nonnil error tag
reaches the original Execute caller with a checked false result. -/
theorem KeyParserCall.executeZeroKey {v : State}
    (call : KeyParserCall m flags i signature ⟨op, []⟩ method p u v)
    (parser : EmptyKeyParserCall m flags i sig signature op t p)
    (verifier : VerifierCall m flags i sig signature ⟨op, []⟩ a t)
    (check : ReachedCheckSig m sig hash signature ⟨op, []⟩ s z left right a)
    (start : Constructed m flags i sig (Script.payToPubKeyHashScript hash) s)
    (seq : ZeroKeyPush sig signature op)
    (images : Segment.Installed m
      (SplitFixture.parts i count sig (Script.payToPubKeyHashScript hash) verifierSegments))
    (ok : Segment.Installed m
      (DigestLayout.parts i count sig (Script.payToPubKeyHashScript hash)))
    (size : hash.length = 20) (scratch allocation assignment : Memory) :
    ∃ out, EmptyKeyParserReturn m flags i sig hash signature op method a p v
        scratch allocation assignment out ∧
      out.pc = 0x5000 ∧ (out.regs 0 == 0) = false := by
  obtain ⟨reply, final, branch⟩ := call.answerZeroKey parser scratch
  have frame := parser.returnFrame
  obtain ⟨w, result⟩ := branch.result.returnsWithFrame frame images
  obtain ⟨y, choice, _⟩ := result.chooseWithFrame frame verifier check start
    (parser.signaturePrefix seq) size
  obtain ⟨b, d, back⟩ := result.buildWithFrame choice frame verifier (parserData images)
  obtain ⟨q, r, route⟩ := back.routeWithFrame choice result frame verifier check images ok
  have done := route.stepWithFrame back choice result frame verifier check start ok size
  have error : q.regs 7 ≠ 0 := by
    intro nil
    have passed : keyParses [] = true := (done.1.mp nil).1
    rw [emptyKeyParses] at passed
    contradiction
  have failed := done.2
  rw [ite_eq_right error] at failed
  obtain ⟨issue, _, run⟩ := failed
  obtain ⟨j, c, x, e, fresh, site, answer, skip, f, last, step⟩ := run allocation assignment
  obtain ⟨before, out, path, decode, ret, returned⟩ :=
    step.rejectZeroKey (btcdFlagArgument_clean flags).2 ok seq size
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, verdict⟩ := id returned
  exact ⟨out, ⟨reply, final, w, y, b, d, q, r, j, c, x, e, f, last, branch, result, choice,
    back, route, error, issue, fresh, site, answer, skip, step, before, path, decode, ret,
    returned, verdict⟩, returned.1, verdict⟩

/-- The actual Execute epilogue restores the registers and returns
ErrEvalFalse with the original public frame intact. -/
theorem EmptyKeyParserReturn.observed {v out : State} {scratch allocation assignment : Memory}
    (result : EmptyKeyParserReturn m flags i sig hash signature op method a p v
      scratch allocation assignment out) :
    X86.Execute.Rejected live m old 0 (window 0) 0x7318 0x5000 0x6000 false out := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, observed⟩ := result
  obtain ⟨_, _, _, _, returned, _⟩ := observed
  exact returned

end BtcLean.Impl.ISA.X86.EngineWitness.WithWitness
