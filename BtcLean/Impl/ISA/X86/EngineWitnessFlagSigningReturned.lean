import BtcLean.Impl.ISA.X86.EngineWitnessFlagOrdinary
import BtcLean.Impl.ISA.X86.EngineWitnessFlagDigestAnswer

/-!
  # The x86-64 public signing result across both mode branches

  The missing-output SINGLE branch has a short allocation path.
  Every other method serializes the edited transaction and appends
  the measured method word before returning the verifier result.

  Checked claims:
  * Both paths return through Execute under the original flag word.
  * The selected signature result holds for every permitted service reply.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory Word readLE DisjointRead)
open Spend SpendImages Tokenizer
open RV64.EngineWitness (Segment live old window separate outside high)
open RV64.NewEngine (txCopy tokenizer tokenFields stackStores assigned)
open X86.NewEngine X86.Execute
open KeyHash

set_option maxRecDepth 65536

variable {i : Nat} {signature key : Script.Token} {method : UInt8}
  {m left right : Memory} {s z a t p u w y b d : State} {flags : Script.Flags}
  {q r j : State} {sig hash : List UInt8}

variable {tx : Tx} {input : TxIn} {l n v g c : State} {scratch : Memory}

/-- Either mode branch returns the same specified Boolean to Execute,
including every scratch choice on the selected branch. -/
def SigningReturned (m : Memory) (flags : Script.Flags) (tx : Tx) (i : Nat)
    (sig hash : List UInt8) (signature key : Script.Token) (method : UInt8) (verdict : Bool)
    (a r j v : State) : Prop :=
  if Script.Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i then
    SigningExecuted m flags tx i sig hash signature key method verdict a r j v
  else
    OrdinaryThrough m flags tx i hash signature method v
      (DigestAnswer m flags tx i sig hash signature key method verdict a r j)

/-- Every successful parse continues from its measured signing call
to the public verifier result for that same input and method. -/
theorem RemovalReached.returned
    (reached : RemovalReached m flags i hash signature p r j)
    (route : HandlerRoute m flags i signature key method p d q r)
    (back : VerifierResult m flags i signature key method p y b d)
    (choice : VerifierSelected p w y) (result : ParserResult m flags i signature key method p u w)
    (parser : ParserCall m flags i signature key t p)
    (verifier : VerifierCall m flags i sig signature key a t)
    (check : ReachedCheckSig m sig hash signature key s z left right a)
    (run : Constructed m flags i sig (Script.payToPubKeyHashScript hash) s)
    (caller : ConstructorCaller m tx.body i input sig (Script.payToPubKeyHashScript hash) segments)
    (seq : PushSequence sig [signature, key]) (ok : q.regs 7 = 0)
    (removal : RemovalResult hash signature.data j l n)
    (frame : RemovalScan.Frame hash signature j l)
    (entry : LegacyHashAt m tx.body i hash signature.data method j n v)
    (size : hash.length = 20) (last : signature.data.getLast? = some method)
    {verdict : Bool} (agrees : verdict = keyHashSignature tx i hash signature.data key.data)
    (mode : SigningExecuted m flags tx i sig hash signature key method verdict a r j v) :
    SigningReturned m flags tx i sig hash signature key method verdict a r j v := by
  unfold SigningReturned
  split
  · exact mode
  next regular =>
    rw [SigningExecuted, ite_eq_right regular] at mode
    apply ordinary caller entry mode size regular
    intro out c ret digest fields
    rw [agrees]
    exact reached.answerDigest route back choice result parser verifier check run caller seq ok
      removal frame entry size last ret digest fields

end BtcLean.Impl.ISA.X86.EngineWitness.WithWitness
