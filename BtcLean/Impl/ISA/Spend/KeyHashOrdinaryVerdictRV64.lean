import BtcLean.Impl.ISA.Spend.KeyHashLegacyOriginSignerRV64

/-!
  # The RV64 verifier consumes the ordinary signing digest

  Checked claims:
  * The three measured operands supply the same signature check as the earlier verifier.
  * Every active-stack response returns to the original CHECKSIG handler.
-/

namespace BtcLean.Impl.ISA.Spend.KeyHashFixture

open BtcLean.Script BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Secp256k1
open BtcLean.Impl.ISA.RV64.EngineWitness
open BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

set_option maxRecDepth 32768

variable {i : Nat} {coins : List Coin} {tx : Tx} {input : TxIn} {coin : Coin}
  {signature key : Token} {hash : List UInt8}

open BtcLean.Impl.ISA.RV64.NewEngine

variable {method : UInt8} {verdict : Bool}

/-- The selected ordinary digest reaches the cryptographic check
before any private stack is chosen for that response. Each return
uses the same caller and computed decision. -/
def RVOrdinaryVerdictThrough (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool)
    (next : State → State → Prop) : Prop :=
  let sig := input.scriptSig.code.val
  let m := verifierMemory tx.body i input sig hash
  let digest := (Sighash.legacy (keyHashCode hash signature.data) tx i method.toUInt32).bytes
  RVSignerThrough tx i input hash signature key method verdict fun _ _ _ x _ c =>
    ∃ j u g before a,
      RVSignerOrigin tx i input hash signature key method verdict j u ∧
      Core.Heap.Preserved live old 296 u.mem x.mem ∧ SigningUpper u.mem x.mem ∧
      VerifierDigest u c digest ∧ ProofAt j c g ∧ proofVerdict g = verdict ∧
      ProofRequest signature key g digest ∧ CheckSigCall m i sig hash signature key before a ∧
      ∀ scratch, ∃ s y, ProofGrant scratch g s ∧ ProofReturned s y ∧
        y.regs 10 = parseBit verdict ∧ ProofHandler a y signature verdict ∧ next a y

/-- From the actual return slice, the loaded key and the shortened
signature, the primitive and four checked returns reach the selected
handler with its independent Script result. -/
theorem RVLegacySigner.reply {next : State → State → Prop}
    (path : RVLegacySigner tx i input hash signature key method verdict)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (valid : i < tx.body.inputs.val.length) (fit : tx.body.inputs.val.length ≤ 2 ^ 21)
    (size : hash.length = 20)
    (more : ∀ {before a y},
      CheckSigCall (verifierMemory tx.body i input input.scriptSig.code.val hash)
        i input.scriptSig.code.val hash signature key before a →
      CheckSigCode a.mem → ProofHandler a y signature verdict → next a y) :
    RVOrdinaryVerdictThrough tx i input hash signature key method verdict next := by
  unfold RVOrdinaryVerdictThrough
  apply RVSignerThrough.linked path unlock
  rintro j u _ _ _ _ _ c prior held upper ret ⟨_, _, _, _, _, _, bytes⟩
  have data := ret.verifier held upper bytes
  have ready := prior
  obtain ⟨_, before, a, z, r, t, x, s1, t1, caller, code, route, call, step, rem, origin,
    removal, entry, saved, actual, digest, expected⟩ := prior
  have images := proofInstalled valid fit unlock size input
  obtain ⟨g, state⟩ := data.present entry removal origin rem images
  have agrees := state.agreesWith origin (state.digestOf data) actual
    (bytes.trans (congrArg Hash256.bytes digest.symm)) expected
  have request := state.requestOf data origin
  refine ⟨j, u, g, before, a, ready, held, upper, data, state, agrees, request, caller, ?_⟩
  intro scratch
  obtain ⟨s, grant⟩ := request.grantOf scratch (request.acceptOf scratch)
  obtain ⟨y, done⟩ := grant.returns state rem origin step route
  have handler := done.handlerOf grant state rem step call origin data entry removal saved agrees
  exact ⟨s, y, grant, done, handler.bit, handler, more caller code handler⟩

end BtcLean.Impl.ISA.Spend.KeyHashFixture
