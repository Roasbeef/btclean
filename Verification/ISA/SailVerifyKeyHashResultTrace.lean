import SailVerifyKeyHashThroughResult

/-!
  # Witnessing the paired interpreter result

  Checked claims:
  * One admitted execution links the measured operands to the
    verifier bit and the separate success flag on the helper return.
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

open Core.Legacy (caller)
open Core.SecpParse (Pair32 Faithful)
open BtcLean.Secp256k1

variable {hash signature key left right : List UInt8} {encode : Point → Vector UInt8 64}
  {sig : Nat → Nat → Vector UInt8 64} {ok : Bool}
  {ptr address array : Word} {s t u v w x p n o z : State}
  {tx : Tx} {i : Nat} {coin : Coin} {input : TxIn} {sign pub : Script.Token}
  {coins : List Coin} {block : BtcLean.Block} {method : UInt8}
  {next : Word → Word → Word → State → Prop}

/-- One connected execution reaches the actual verdict byte
through the selected caller, parser responses and checked returns. -/
def ResultTrace (encode : Point → Vector UInt8 64) (sig : Nat → Nat → Vector UInt8 64)
    (tx : Tx) (i : Nat) (input : TxIn) (coin : Coin) (hash : List UInt8)
    (sign pub : Script.Token) (method : UInt8) (left right : List UInt8) (ok : Bool)
    (ptr address array : Word) (z : State) : Prop :=
  let supplied := caller tx i coin
  ∃ fresh, ∃ h out last s t w x v p n o u : State,
    @Observed supplied input.scriptSig.code.val hash sign.data pub.data
      ptr address array fresh h out last ∧
    @AtHandler supplied hash sign.data pub.data ptr address array last s ∧
    SingleCall tx i coin hash sign.data pub.data method ok ptr address array s t w x ∧
    Verified encode sig sign.data pub.data left right x v p n o ok ∧
    o.pc = coreRV64CheckECDSASignatureBase + 342 ∧ o.regs 10 = (if ok then 1 else 0) ∧
    @Published supplied hash sign.data pub.data ok ptr address array t w o u z ∧
    z.pc = coreRV64EvalScriptBase + 7352 ∧ z.regs 10 = 1 ∧
    readLE z.mem (Verify.child sp + 202) 1 = (if ok then 1 else 0)

/-- Every paired continuation admits an actual verifier response
and reaches the next instruction with the tested Boolean byte. -/
theorem ThroughResult.witness
    (run : ThroughResult encode sig tx i input coin hash sign pub method left right ok next) :
    ∃ ptr address array z,
      ResultTrace encode sig tx i input coin hash sign pub method left right ok
        ptr address array z ∧ next ptr address array z := by
  let supplied := caller tx i coin
  obtain ⟨ptr, address, array, fresh, h, out, last, s, obs, handler, t, w, x, v, p, start,
    accepted, finish⟩ := @ThroughHandler.witness supplied _ _ _ _ _ run
  obtain ⟨n, o, responses⟩ := accepted.witness
  obtain ⟨step, u, z, result, after⟩ := finish n o responses
  have back := result.2.2.1
  exact ⟨ptr, address, array, z, ⟨fresh, h, out, last, s, t, w, x, v, p, n, o, u,
    obs, handler, start, step, step.1.pc, step.1.result, result, back.pc, back.success,
    back.byte⟩, after⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.ThroughResult.witness

end BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash
