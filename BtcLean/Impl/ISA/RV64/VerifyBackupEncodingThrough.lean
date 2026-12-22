import BtcLean.Impl.ISA.RV64.VerifyBackupSelectedEncoding

/-!
  # Extending the checked RV64 signature encoding outcome

  Retain both caller states and the actual helper invocation. The
  continuation runs once per reached result after any admitted service
  replies, and cannot select a different decoder or fresh entry state.

  Checked claims:
  * Every postcondition proved at the same six reached states extends the path.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Scan (Framed)
open VerifyWitness (sp away)
open VerifySequencePool (permissions)
open Verify
open BtcLean.Script (Flags)
open KeyHash (HandlerHistory Compared PairRemoved AfterPair Decided AtCompare)

set_option maxRecDepth 65536

variable {m heap : Memory} {s t u v w z out call reply result : State}
  {sig hash left right : List UInt8} {flags : Flags} {signature key : Script.Token}
  {array ptr address fresh : Word} [supplied : Core.CallerMemory (BitVec 64)]

open KeyHash (AtEncoding Entered)

/-- Keep the digest response, saved caller, handler, helper call and
encoding branch fixed when extending a signature execution. -/
theorem EncodingThrough.extend
    {before after : State → State → State → State → State → State → Prop}
    (path : EncodingThrough flags sig hash signature key ptr address array fresh s t before)
    (step : ∀ out w z first site result,
      DigestReturn flags signature.data key.data ptr address array fresh t out →
      Published flags hash signature.data key.data ptr address array fresh s t out w →
      Entered hash [(ptr, signature.data), (address, key.data)] array 4 4
        (0x10000 + 25) 172 2240 z (lockingFrame flags s w) →
      AtEncoding hash signature.data key.data ptr address array z first site
        (lockingFrame flags s w) →
      EncodingResult flags hash signature.data key.data ptr address array first site result →
      before out w z first site result → after out w z first site result) :
    EncodingThrough flags sig hash signature key ptr address array fresh s t after := by
  unfold EncodingThrough at path ⊢
  apply path.extend
  rintro out w z done pub start ⟨first, site, result, invoked, outcome, prior⟩
  exact ⟨first, site, result, invoked, outcome,
    step out w z first site result done pub start invoked outcome prior⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
