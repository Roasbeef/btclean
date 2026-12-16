import BtcLean.Impl.ISA.Spend.KeyHashOrdinaryWitnessRV64

/-!
  # The public RV64 return for ordinary signing

  Checked claims:
  * The checked terminal caller has depth zero and agrees with Script for either verdict.
  * The universal path has an explicit witness using zero private stacks.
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

open BtcLean.Impl.ISA.RV64.Execute

/-- With zero private stacks the public handler uses the same verifier,
actual digest, checked ECDSA arguments and measured return bit. -/
def RVOrdinaryPath (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool) (t : State) : Prop :=
  let sig := input.scriptSig.code.val
  let m := verifierMemory tx.body i input sig hash
  let scratch : Memory := fun _ => 0
  let digest := (Sighash.legacy (keyHashCode hash signature.data) tx i method.toUInt32).bytes
  ∃ j u x v z c g before a s y e f result : State,
    RVSignerOrigin tx i input hash signature key method verdict j u ∧
    Core.Heap.Preserved live old 296 u.mem x.mem ∧ SigningUpper u.mem x.mem ∧
    DriverReturned x.mem v z ∧ SignerReturned x.mem z c ∧ VerifierDigest u c digest ∧
    ProofAt j c g ∧ proofVerdict g = verdict ∧ ProofRequest signature key g digest ∧
    ProofGrant scratch g s ∧ ProofReturned s y ∧ y.regs 10 = parseBit verdict ∧
    CheckSigCall m i sig hash signature key before a ∧ ProofHandler a y signature verdict ∧
    ProofSource signature verdict scratch a y e ∧
    ProofStep m i sig hash verdict a e f result ∧ ProofOutcome m verdict result t

/-- A successful key parse selects an actual run with stack depth zero,
the public nil or error interface, and the retained true byte on success. -/
theorem RVOrdinaryExecute.witness
    (run : RVOrdinaryExecute tx i input hash signature key method verdict)
    (passed : keyParses key.data = true) :
    let m := verifierMemory tx.body i input input.scriptSig.code.val hash
    ∃ t, RVOrdinaryPath tx i input hash signature key method verdict t ∧
      PushReturned live m old (window 0) 0x5000 0x6000 0 verdict t ∧
      (t.regs 10 == 0) = verdict ∧ (verdict = true → t.mem acceptedPtr = 1) := by
  let scratch : Memory := fun _ => 0
  unfold RVOrdinaryExecute RVOrdinaryVerdictThrough at run
  obtain ⟨_, _, _, x, _, v, z, c, driver, returned, j, u, g, before, a, origin, kept,
    upper, digest, state, agrees, request, caller, replies⟩ := RVSignerThrough.witness run passed
  obtain ⟨s, y, grant, back, bit, handler, steps⟩ := replies scratch
  obtain ⟨e, f, result, t, source, step, outcome, ok⟩ := steps scratch
  refine ⟨t, ⟨j, u, x, v, z, c, g, before, a, s, y, e, f, result, origin, kept, upper,
    driver, returned, digest, state, agrees, request, grant, back, bit, caller, handler, source,
    step, outcome⟩, ?_⟩
  obtain ⟨_, _, _, _, done, held⟩ := outcome
  exact ⟨done, ok, held⟩

/-- The universal execution and one concrete path agree at the public
interface, including the empty stack and retained successful byte. -/
def RVOrdinaryPublic (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool) : Prop :=
  let m := verifierMemory tx.body i input input.scriptSig.code.val hash
  RVOrdinaryExecute tx i input hash signature key method verdict ∧
    ∃ t, RVOrdinaryPath tx i input hash signature key method verdict t ∧
      PushReturned live m old (window 0) 0x5000 0x6000 0 verdict t ∧
      (t.regs 10 == 0) = verdict ∧ (verdict = true → t.mem acceptedPtr = 1)

/-- Weight-bounded membership gives the universal result and an actual
public return that agrees with the independent spending rule. -/
theorem rvOrdinaryPublic_of_weight {b : Block} (weight : b.WeightWithinLimit)
    (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (regular : ¬(Sighash.isSingle method.toUInt32 ∧ tx.body.outputs.val.length ≤ i)) :
    RVOrdinaryPublic tx i input hash signature key method (scriptCheck .none coins i tx) := by
  have run := rvOrdinaryExecute_of_weight weight member ordered selected spent unlock locking
    size same passed last regular
  exact ⟨run, run.witness passed.1⟩

end BtcLean.Impl.ISA.Spend.KeyHashFixture
