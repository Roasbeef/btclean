import SailExecuteKeyRouteReceiver

/-!
  # The verifier receiver or the actual error allocation

  Retain the original transaction at the interface test. On
  failure the copies contain the cleared object and the caller
  spills both real error words before requesting a new object.

  Checked claims:
  * The measured branch selects either the full verifier input
      or the actual typed request and error pair.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Spend (PushSequence keyParses signatureParses)
open EngineWitness.KeyHash (checkSigSP ParseIssue verifierDataInstalled SigVerifierCall IssueCall)

set_option maxRecDepth 65536

variable {tx : Tx} {input : TxIn} {i : Nat} {h : List UInt8} {signature key : Script.Token}
  {a s t u out v w y z b d r : State} {method : UInt8}

/-- The measured parser outcomes determine the next call. Both
arguments are read at the actual reached states. -/
structure RouteView (z r : State) (body : TxBody) (i : Nat) (h : List UInt8)
    (signature key : Script.Token) (method : UInt8) : Prop where
  /-- The handler still sees the selected transaction through the engine. -/
  bodyAt : Spend.TxFixture.BodyAt z.mem (z.regs 16 + 8) i body
  /-- The caller supplied the entire signing method byte. -/
  last : signature.data.getLast? = some method
  /-- The copied interface records both independent parser decisions. -/
  accepted : z.regs 13 = 0 ↔
    keyParses key.data = true ∧ signatureParses signature.data.dropLast = true
  /-- A nil pair reaches the measured verification method with its receiver. -/
  verify : z.regs 13 = 0 → SigVerifierCall z r ∧ ReceiverView r body i h signature key method
  /-- Failure retains the cleared copy and saves both error words
  before requesting the actual 24-byte script error. -/
  issue : z.regs 13 ≠ 0 →
    (∀ j, j < 36 → readLE z.mem (checkSigSP + 432 + word (8 * j)) 8 = 0) ∧
    IssueCall z r ∧
    readLE r.mem (checkSigSP + 384) 8 = btcdRV64ErrorStringITabBase ∧
    readLE r.mem (checkSigSP + 728) 8 = btcdRV64ECDSAParseErrorBase ∧
    ParseIssue r.mem ∧
    ScriptErrorInfo r.mem btcdRV64ScriptErrorTypeBase btcdRV64ScriptErrorPointerTypeBase
      btcdRV64ErrorITabBase btcdRV64ErrorStringITabBase ∧
    ∀ digest, Secp256k1.Ecdsa.verifyEncoded false key.data signature.data.dropLast digest =
      false

/-- The two moves and interface test carry all original verifier
arguments to the method or both error words to the allocator. -/
theorem RoutePath.read (route : RoutePath signature d z r) (built : BuildPath t w y b d)
    (ret : ParserReturn t v w method signature key)
    (path : ParsePath tx i input h signature key a s t u out method)
    (bounds : Spend.TxLimits tx.body) (selected : tx.body.inputs.val[i]? = some input)
    (unlock : PushSequence input.scriptSig.code.val [signature, key]) (size : h.length = 20) :
    RouteView z r tx.body i h signature key method := by
  have liveArgs := route.receiver built ret path bounds selected unlock size
  have entry := path.entry.encoding.parser
  obtain ⟨choice, _, back, _, output, _⟩ := built
  refine ⟨route.copy.transaction output back choice ret.1 entry bounds selected rfl unlock size,
    path.entry.encoding.last, route.copy.accepted output back ret.1, liveArgs, ?_⟩
  intro bad
  have valid := (List.getElem?_eq_some_iff.mp selected).choose
  have fit := bounds.inputs.trans (by decide : 2 ^ 15 ≤ 2 ^ 21)
  have data := verifierDataInstalled valid fit unlock size input
  exact ⟨(route.copy.rejected output back ret.1 bad).2.2.1,
    route.call.failure route.copy output back choice ret.1 entry data bad⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.RoutePath.read

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
