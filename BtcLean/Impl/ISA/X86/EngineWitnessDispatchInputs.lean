import BtcLean.Impl.ISA.X86.EngineWitnessDispatchRequest
import BtcLean.Impl.ISA.Spend.ScriptCrypto

/-!
  # The ECDSA request for two Script pushes

  Checked claims:
  * The record and three measured slices agree with the parsed data.
  * The original pushes give both size bounds without fixing a signature width.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead storeLE readLE_store64)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (old live window separate outside interval)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {body : TxBody} {i n : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}
  {m heap scratch first second third fourth : Memory}
  {s t u v a b c d e f g j k x y z : State} {p : Permissions}

variable {tx : Tx} {hash sig : List UInt8} {w : State}
  {input : TxIn} {signature key : Script.Token}

open BtcLean.Impl.ISA.RV64.EngineWitness (low)
variable {o j l z result out dest : State} {link : Word} {bytes : List UInt8}


/-- The three actual arguments are the unmodified public key,
the signature prefix and the missing-output digest. -/
def CryptoInputs (signature key : Script.Token) (f : State) : Prop :=
  ShaReply.argument f.mem (f.regs 0) (f.regs 3) = key.data ∧
  ShaReply.argument f.mem (f.regs 7) (f.regs 6) = signature.data.dropLast ∧
  ShaReply.argument f.mem (f.regs 9) (f.regs 10) = Script.Sighash.one.bytes

/-- The checked selector transfers all three fields of the same
record into the actual signature call. -/
theorem CryptoReadback.inputs (bytes : CryptoReadback d f)
    (call : DispatchCall y d) (returned : SingleReturned g y)
    (args : TxRead.slice d.mem (packetPtr + 8) = key.data ∧
      TxRead.slice d.mem (packetPtr + 32) = signature.data.dropLast) :
    CryptoInputs signature key f := by
  obtain ⟨pub, der, digest⟩ := bytes
  rw [call.packet] at pub der digest
  exact ⟨pub.trans args.1, der.trans args.2, digest.trans (call.digest returned)⟩

/-- The measured key and signature prefix satisfy the service's
length checks at this call, independently of the digest value. -/
theorem CryptoAt.requestFields (crypto : CryptoAt d e f)
    (actualKey : ShaReply.argument f.mem (f.regs 0) (f.regs 3) = key.data)
    (actualDER : ShaReply.argument f.mem (f.regs 7) (f.regs 6) = signature.data.dropLast)
    (unlock : PushSequence sig [signature, key])
    (reached : DispatchAt j y d) (route : SelectorAt d e)
    (access : CryptoAccess f) : CryptoRequest f := by
  have pub := congrArg List.length actualKey
  have der := congrArg List.length actualDER
  simp only [ShaReply.argument, List.length_ofFn, List.length_dropLast] at pub der
  apply crypto.requestWithin (crypto.frame route) reached access
  · rw [pub]
    exact unlock.bounds _ (by simp)
  rw [der]
  have bound := (unlock.bounds signature (by simp)).2
  omega

/-- The public key has positive length at most 520 and removing the
method byte leaves fewer than 520 signature bytes. Both bounds apply
at the measured registers of the reached service request. -/
theorem CryptoInputs.request (bytes : CryptoInputs signature key f)
    (unlock : PushSequence sig [signature, key])
    (reached : DispatchAt j y d) (route : SelectorAt d e)
    (crypto : CryptoAt d e f) (access : CryptoAccess f) : CryptoRequest f :=
  crypto.requestFields bytes.1 bytes.2.1 unlock reached route access

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
