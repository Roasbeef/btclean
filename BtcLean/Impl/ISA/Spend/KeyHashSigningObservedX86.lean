import BtcLean.Impl.ISA.Spend.KeyHashSigningCall
import BtcLean.Impl.ISA.X86.EngineWitnessFlagSigningObserved
import BtcLean.Impl.ISA.X86.EngineWitnessFlagParserSelected
import BtcLean.Impl.ISA.X86.EngineWitnessFlagRemovalSelected
import BtcLean.Impl.ISA.X86.EngineWitnessFlagParseErrorObserved

/-!
  # A concrete x86-64 CHECKSIG path after admitted encoding

  The actual parser replies select the branch. A parse error returns
  through the typed error path. A successful parse reaches the signer
  and verifier on that very CHECKSIG frame.

  Checked claims:
  * The observed caller comes from the selected CHECKSIG execution.
  * The public nil test agrees with the verdict for either parse outcome.
-/

namespace BtcLean.Impl.ISA.Spend.FlaggedConstructors

open BtcLean.Script BtcLean.Secp256k1
open BtcLean.Impl.Btcd.RiscV (Memory readLE)
open SpendImages Tokenizer

set_option maxRecDepth 65536

open X86.EngineWitness X86.EngineWitness.KeyHash X86.EngineWitness.WithWitness
open X86 (State)

variable {tx : Tx} {mr mx : Memory} {flags : Script.Flags} {i : Nat} {sig hash : List UInt8}
  {signature key : Token} {method : UInt8} {ok : Bool}
  {p c rf : Btcd.RiscV.State} {q d xf : X86.State}

/-- One checked parser exit leads to the recorded public state via
the actual handler branch on its parse result. -/
def SigningObservedX86 (m : Memory) (flags : Script.Flags) (tx : Tx) (i : Nat)
    (sig hash : List UInt8) (signature key : Token) (method : UInt8) (ok : Bool)
    (p c rf out : State) : Prop :=
  ∃ u w y h l j k,
    ParserSelected m p c method signature key u ∧
    ParserResult m flags i signature key method p u w ∧ VerifierSelected p w y ∧
    VerifierResult m flags i signature key method p y h l ∧
    HandlerRoute m flags i signature key method p l j k ∧
    (j.regs 7 = 0 ↔ keyParses key.data = true ∧ signatureParses signature.data.dropLast = true) ∧
    if j.regs 7 = 0 then
      SigVerifierCall j k ∧
      ∃ next last callee,
        RemovalReached m flags i hash signature p k next ∧
        RemovalSelected m hash signature next last ∧
        LegacyHashAt m tx.body i hash signature.data method next last callee ∧
        SigningObserved m flags tx i sig hash signature key method ok rf k next callee out
    else
      IssueCall j k ∧
      ∃ v z b e f last, FreshIssue m k v ∧ ClassifyCall v z ∧ ClassAnswer m z b ∧
        Skipped signature b e ∧
        SigStep m i sig hash rf e f last (registers flags i (payToPubKeyHashScript hash))
          (btcdFlagArgument flags) ∧ ParseErrorObserved m last out ok

/-- The selected x86-64 parser and signing calls return to the same
public Execute caller, with its error register reporting the verdict. -/
theorem SigningReachedAt.observeX86
    {other : Btcd.RiscV.State → Btcd.RiscV.State → Prop}
    (run : SigningReachedAt mr mx flags tx.body i sig hash signature key method p q c d rf xf ok
      other (SigningReturned mx flags tx i sig hash signature key method ok xf)) :
    ∃ out, SigningObservedX86 mx flags tx i sig hash signature key method ok q d xf out ∧
      out.pc = 0x5000 ∧ (out.regs 0 == 0) = ok := by
  obtain ⟨u, parsed, w, y, h, l, j, k, result, select, back, route, success, same, branch⟩ :=
    selectParser mx run.xPath
  by_cases passed : j.regs 7 = 0
  · rw [ite_eq_left passed] at branch
    obtain ⟨next, removal, scan⟩ := success passed
    obtain ⟨last, found, callee, request, answer⟩ := scan.select mx
    obtain ⟨out, observed, pc, bit⟩ := answer.observe
    refine ⟨out, ⟨u, w, y, h, l, j, k, parsed, result, select, back, route, same, ?_⟩, pc, bit⟩
    rw [ite_eq_left passed]
    exact ⟨branch, next, last, callee, removal, found, request, observed⟩
  rw [ite_eq_right passed] at branch
  obtain ⟨issue, _, replies⟩ := branch
  obtain ⟨v, z, b, e, fresh, call, classed, skip, f, last, step, terminal⟩ := replies mx mx
  obtain ⟨out, observed, pc, bit⟩ := terminal.observe
  refine ⟨out, ⟨u, w, y, h, l, j, k, parsed, result, select, back, route, same, ?_⟩, pc, bit⟩
  rw [ite_eq_right passed]
  exact ⟨issue, v, z, b, e, f, last, fresh, call, classed, skip, step, observed⟩

end BtcLean.Impl.ISA.Spend.FlaggedConstructors
