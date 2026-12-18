import SailVerifyKeyHashHandler

/-!
  # RV64 CHECKSIG with both original operands in Sail

  Checked claims:
  * Both argument vectors are read from the actual helper state.
    The PC and return link come from the same paired call.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.SpendImages
open VerifySequencePool (Images permissions respond)
open VerifySequenceFixture (live regs)
open VerifyWitness (fill sp)
open VerifySplitFixture (memory)
open VerifySplitFixture.KeyHash
open CoreSequence (Across PairedPath PairedRun checked paired)

set_option maxRecDepth 65536

variable [Core.CallerMemory (BitVec 64)]
variable {sig hash signature key : List UInt8} {ptr address array fresh : Word}
  {s t v z : State} {P Q : Word → Word → Word → State → Prop}

/-- The two original vectors, the base signature version and the
clear flags arrive at the linked helper with the real caller link. -/
def SignatureCall (hash signature key : List UInt8) (ptr address array : Word)
    (z t : State) : Prop :=
  AtSigCall hash signature key ptr address array z t ∧
    PairedPath z t ∧ Loaded permissions Images t.mem ∧
    t.pc = coreRV64EvalCheckSigBase ∧ t.regs 1 = coreRV64EvalScriptBase + 7352 ∧
    SigOperands signature key ptr address t ∧ SigContext t

/-- Pairing the actual helper call preserves all code and binds both
readable vectors to the bytes originally pushed onto the stack. -/
theorem signatureCall (images : Loaded permissions Images z.mem)
    (call : AtSigCall hash signature key ptr address array z t) :
    SignatureCall hash signature key ptr address array z t := by
  obtain ⟨after, path⟩ := paired images (checked call.trace)
  exact ⟨call, path (by rw [call.args.1]; decide), after, call.args.1,
    call.args.2.1, call.operands, call.bind⟩

/-- All permitted hash and comparison replies reach the paired
CHECKSIG helper on a matching commitment. -/
theorem reachSignature {input : TxIn} {coin : Coin} {sigToken keyToken : Script.Token}
    (seq : Spend.PushSequence input.scriptSig.code.val [sigToken, keyToken])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 keyToken.data = hash) :
    ThroughHandler input.scriptSig.code.val hash sigToken.data keyToken.data
      fun ptr address array z =>
        ∃ t, SignatureCall hash sigToken.data keyToken.data ptr address array z t := by
  apply (liftHandler size (reachBoundSigCall seq pk size same)).extend
  rintro ptr address array s z arrived ⟨t, call, _, _⟩
  exact ⟨t, signatureCall arrived.2.2.2 call⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.signatureCall
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.reachSignature

end BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash
