import BtcLean.Impl.ISA.Spend.KeyHashAdmittedTerminal
import BtcLean.Impl.ISA.Spend.KeyHashSigningCall
import BtcLean.Impl.ISA.RV64.EngineWitnessFlagSigningExecute
import BtcLean.Impl.ISA.X86.EngineWitnessFlagSigningExecute

/-!
  # Both btcd signing branches after successful encoding

  The measured handler reuses the original flag word and the method from
  the selected signature. The special SINGLE branch returns to Execute's
  caller for every removal, allocation and signature response. Regular
  modes reach the script filter with the original transaction still loaded.

  Checked claims:
  * Key or signature parse errors still reach the public rejection.
  * Both handlers select the hash mode using the reached call.
  * Missing-output SINGLE returns the independent signature test.
-/

namespace BtcLean.Impl.ISA.Spend.FlaggedConstructors

open BtcLean.Script BtcLean.Secp256k1
open BtcLean.Impl.Btcd.RiscV (Memory readLE)
open SpendImages Tokenizer

set_option maxRecDepth 65536

variable {mr mx rl rr xl xr : Memory} {flags : Flags} {tx : Tx}
  {i : Nat} {input : TxIn} {sig hash : List UInt8} {signature key : Token} {method : UInt8}
  {rv rz rf r p u a : Btcd.RiscV.State} {x xz xf g q v b : X86.State}

/-- Every admitted key and signature reaches the actual mode selection
or a parser error return. Missing-output SINGLE returns the selected
signature verdict through the checked Execute epilogue. -/
theorem AdmittedKey.execute
    (admitted : AdmittedKey mr mx flags tx.body i signature key method p q u v a b)
    (enc : EncodingReached mr mx flags tx.body i signature key p q method u v)
    (parser : ParserReached mr mx flags tx.body i signature key r g p q)
    (calls : VerifierReached mr mx flags tx.body i sig signature key rf xf r g)
    (check : CheckReached mr mx flags tx.body i sig hash signature key rv x rz xz rl rr xl xr rf xf)
    (run : Returned mr mx flags tx.body i input sig (payToPubKeyHashScript hash) rv x)
    (seq : PushSequence sig [signature, key]) (size : hash.length = 20) :
    let verdict := keyHashSignature tx i hash signature.data key.data
    SigningReachedAt mr mx flags tx.body i sig hash signature key method p q a b rf xf verdict
      (RV64.EngineWitness.WithWitness.SigningExecuted
        mr flags tx i sig hash signature key method verdict rf)
      (X86.EngineWitness.WithWitness.SigningExecuted
        mx flags tx i sig hash signature key method verdict xf) := by
  have replies := admitted.terminal enc parser calls check run seq size
  have removal := replies.remove parser calls check run seq size
  have signing := removal.sign parser calls run seq size
  have last : signature.data.getLast? = some method :=
    List.getLast?_eq_some_iff.mpr ⟨_, enc.payload⟩
  constructor
  · apply signing.rvPath.continueWith
    rintro u ⟨s, y, f, h, j, k, result, choice, back, route, success, terminal⟩
    refine ⟨s, y, f, h, j, k, result, choice, back, route, ?_, terminal⟩
    intro good
    obtain ⟨next, removal, scan⟩ := success good
    refine ⟨next, removal, scan.continueWith ?_⟩
    rintro _ _ done ⟨callee, entry, view⟩
    have mode := RV64.EngineWitness.WithWitness.signingBranch run.rvCaller entry view
    exact ⟨callee, entry, removal.execute route back choice result parser.rvCall calls.rvCall
      check.rvPath run.rvPath run.rvCaller seq good done entry size last mode rfl⟩
  apply signing.xPath.continueWith
  rintro u ⟨s, y, f, h, j, k, result, choice, back, route, success, terminal⟩
  refine ⟨s, y, f, h, j, k, result, choice, back, route, ?_, terminal⟩
  intro good
  obtain ⟨next, removal, scan⟩ := success good
  refine ⟨next, removal, scan.continueWithFrame ?_⟩
  rintro _ _ done frame ⟨callee, entry, view⟩
  have mode := X86.EngineWitness.WithWitness.signingBranch run.xCaller entry view
  exact ⟨callee, entry, removal.execute route back choice result parser.xCall calls.xCall
    check.xPath run.xPath run.xCaller seq good done frame entry size last mode rfl⟩

end BtcLean.Impl.ISA.Spend.FlaggedConstructors
