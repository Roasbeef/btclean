import BtcLean.Impl.ISA.Spend.ZeroKeyPush
import BtcLean.Impl.ISA.RV64.EngineWitnessZeroKeyParseExit
import BtcLean.Impl.ISA.RV64.EngineWitnessFlagParseErrorObserved

/-!
  # The RV64 Execute return after an empty public key

  The proof follows the failed key parser through the verifier, the
  error classifier and the final pop. The signature parser and the
  signature verification primitive are both unreachable on this path.

  Checked claims:
  * For every parser and error service scratch choice, the original
    caller observes ErrEvalFalse with zero remaining stack depth.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Script
open Spend SpendImages Tokenizer
open RV64.NewEngine RV64.Execute
open KeyHash

set_option maxRecDepth 65536

variable {i count : Nat} {signature : Script.Token} {method op : UInt8}
  {m left right : Memory} {s z a t p u w y b d q r : State} {flags : Script.Flags}
  {sig hash : List UInt8}

/-- The prefix before the method byte fits in the original signature
capacity when the following push contains an empty public key. -/
theorem EmptyKeyParserCall.signaturePrefix
    (call : EmptyKeyParserCall m flags i sig signature op s t)
    (unlock : ZeroKeyPush sig signature op) :
    (word signature.data.dropLast.length).toNat ≤
      (sliceCapacity 0 sig.length signature.opcode).toNat := by
  have pos := call.sigBytes.2.2.2.1
  have wider : OpcodeTable.width signature.opcode ≠ 1 := by
    intro one
    obtain ⟨tail, _, _, _, _, read, _⟩ := unlock
    rw [(Token.read_consumes read).1] at one
    rw [OpcodeTable.read_of_width_one signature.opcode tail one] at read
    obtain ⟨eq, _⟩ := Prod.mk.inj (Option.some.inj read)
    rw [← eq] at pos
    exact Nat.lt_irrefl 0 pos
  have short := unlock.length
  have bound := unlock.parses
  rw [Parses, unlock.readAll] at bound
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Token.byteSize] at bound
  rw [List.length_dropLast, sliceCapacity, ite_eq_right wider, word, word,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- The actual key parser, verifier return, error classification and
final Execute return share the same engine and scratch choices. -/
def EmptyKeyParserReturn (m : Memory) (flags : Script.Flags) (i : Nat)
    (sig hash : List UInt8) (signature : Script.Token) (op method : UInt8) (a p v : State)
    (scratch allocation assignment : Memory) (out : State) : Prop :=
  ∃ reply u w y b d q r j c x e f last,
    EmptyKeyParserExit m flags i signature op method p v scratch reply u ∧
    ParserResult m flags i signature ⟨op, []⟩ method p u w ∧
    VerifierSelected p w y ∧
    VerifierResult m flags i signature ⟨op, []⟩ method p w y b d ∧
    HandlerRoute m flags i signature ⟨op, []⟩ method p d q r ∧
    q.regs 13 ≠ 0 ∧ IssueCall q r ∧ FreshIssue allocation r j ∧
    ClassifyCall j c ∧ ClassAnswer assignment c x ∧ Skipped signature x e ∧
    SigStep m i sig hash a e f last
      (registers flags i (Script.payToPubKeyHashScript hash)) (btcdFlagArgument flags) ∧
    ParseErrorObserved m last out false

/-- The linked empty-key parser rejects the key. Its nonnil error tag
reaches the original Execute caller with a checked false result. -/
theorem KeyParserCall.executeZeroKey {v : State}
    (call : KeyParserCall m flags i signature ⟨op, []⟩ method p u v)
    (entry : SignatureEncodingFrame m flags i signature p u method)
    (parser : EmptyKeyParserCall m flags i sig signature op t p)
    (verifier : VerifierCall m flags i sig signature ⟨op, []⟩ a t)
    (check : ReachedCheckSig m flags i sig hash signature ⟨op, []⟩ s z left right a)
    (start : Constructed m flags i sig (Script.payToPubKeyHashScript hash) s)
    (seq : ZeroKeyPush sig signature op)
    (images : Segment.Installed m
      (SplitFixture.parts i count sig (Script.payToPubKeyHashScript hash) verifierSegments))
    (ok : Segment.Installed m
      (DigestLayout.parts i count sig (Script.payToPubKeyHashScript hash)))
    (size : hash.length = 20) (scratch allocation assignment : Memory) :
    ∃ out, EmptyKeyParserReturn m flags i sig hash signature op method a p v
        scratch allocation assignment out ∧
      out.pc = 0x5000 ∧ (out.regs 10 == 0) = false := by
  obtain ⟨reply, final, branch⟩ := call.answerZeroKey entry parser scratch
  have frame := parser.signatureFrame
  obtain ⟨w, result⟩ := branch.result.returnsWithFrame frame images
  obtain ⟨y, choice, _⟩ := result.chooseWithFrame frame verifier check start
    (parser.signaturePrefix seq) size
  obtain ⟨b, d, back⟩ := result.buildWithFrame choice frame (parserData images)
  obtain ⟨q, r, route⟩ := back.routeWithFrame choice result frame verifier check images ok
  have done := route.terminalWithFrame back choice result frame verifier check ok size
  have error : q.regs 13 ≠ 0 := by
    intro nil
    have passed : keyParses [] = true := (done.1.mp nil).1
    rw [emptyKeyParses] at passed
    contradiction
  have failed := done.2
  rw [ite_eq_right error] at failed
  obtain ⟨issue, _, run⟩ := failed
  obtain ⟨j, c, x, e, fresh, site, answer, skip, f, last, step, ret⟩ :=
    run allocation assignment
  obtain ⟨out, observed, pc, bit⟩ := ret.observe
  exact ⟨out, ⟨reply, final, w, y, b, d, q, r, j, c, x, e, f, last, branch, result, choice,
    back, route, error, issue, fresh, site, answer, skip, step, observed⟩, pc, bit⟩

/-- The original Execute caller receives ErrEvalFalse with zero stack
depth, its registers restored and all live regions preserved. -/
theorem EmptyKeyParserReturn.observed {v out : State} {scratch allocation assignment : Memory}
    (result : EmptyKeyParserReturn m flags i sig hash signature op method a p v
      scratch allocation assignment out) :
    PushReturned live m old (window 0) 0x5000 0x6000 0 false out := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, observed⟩ := result
  obtain ⟨_, _, _, _, returned, _⟩ := observed
  exact returned

end BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness
