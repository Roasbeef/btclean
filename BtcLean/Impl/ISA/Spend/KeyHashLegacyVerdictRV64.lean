import BtcLean.Impl.ISA.RV64.EngineWitnessProofHandler
import BtcLean.Impl.ISA.Spend.KeyHashLegacyCryptoRV64

/-!
  # RV64 verification on the exceptional SINGLE path

  Checked claims:
  * The original caller receives the result of the scoped ECDSA
    primitive through the four linked returns.
  * The measured x10 value agrees with the independent Script verdict
    for every choice of the private stack at each earlier service.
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

variable {expected : UInt8} {verdict : Bool}

/-- Extend the measured crypto invocation on its actual selected caller.
Each response can be followed through the checked four returns.
The surrounding caller and both original arguments remain available. -/
theorem RVProofThrough.advance {P Q : State → State → State → Prop}
    (path : RVProofThrough tx i input hash signature key expected verdict P)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (more : ∀ {before a j c g},
      let m := verifierMemory tx.body i input input.scriptSig.code.val hash
      CheckSigCall m i input.scriptSig.code.val hash signature key before a →
      CheckSigCode a.mem → ProofRequest signature key g → proofVerdict g = verdict →
      (∀ {scratch s}, ProofGrant scratch g s → ∃ y, ProofReturned s y) →
      (∀ {scratch s y}, ProofGrant scratch g s → ProofReturned s y →
        ProofHandler a y signature verdict) →
      P j c g → Q j c g) :
    RVProofThrough tx i input hash signature key expected verdict Q := by
  obtain ⟨first, flags, pk, len, cap, bytes, trace⟩ := path
  refine ⟨first, flags, pk, len, cap, bytes, ?_⟩
  apply CheckSigThroughIn.continueWith trace
  rintro before a caller linked ⟨s, t, u, out, method, entry, run⟩
  refine ⟨s, t, u, out, method, entry, run.continueWith ?_⟩
  rintro v ⟨w, y, b, d, z, r, x, j, done, choice, back, built, copy, route, ok, call, arg,
    step, now, code, digest, reached, deletion, value, k, l, start, ask, go⟩
  have origin := reached.origin step route copy built back choice done entry.encoding.parser
    ok caller unlock
  have saved := (copy.links built back choice done entry.encoding.parser).2
  refine ⟨w, y, b, d, z, r, x, j, done, choice, back, built, copy, route, ok, call, arg,
    step, now, code, digest, reached, deletion, value, k, l, start, ask, ?_⟩
  intro scratch
  obtain ⟨u1, v1, w1, y1, z1, f, g, grant, fill, move, copied, result, find, read, req, again⟩ :=
    go scratch
  refine ⟨u1, v1, w1, y1, z1, f, g, grant, fill, move, copied, result, find, read, req, ?_⟩
  intro privateStack
  obtain ⟨b1, s1, alloc, trace, mem, scan, t1, removal, kind, a1, raw, hashCall, eq,
    cut, request, branch, live, reply⟩ := again privateStack
  refine ⟨b1, s1, alloc, trace, mem, scan, t1, removal, kind, a1, raw, hashCall, eq, cut, request,
    branch, live, ?_⟩
  intro third
  obtain ⟨d1, c, answer, ret, bytes, e, entered, agrees, rest⟩ := reply third
  refine ⟨d1, c, answer, ret, bytes, e, entered, agrees,
    more caller linked (entered.request ret origin) agrees ?_ ?_ rest⟩
  · intro _ _ response
    exact response.returns entered reached origin step route
  intro _ _ _ response endAt
  rw [Option.some.inj (raw.symm.trans now.last)] at hashCall
  exact endAt.handler response entered reached step call origin ret hashCall removal saved agrees

/-- The crypto service uses the measured nine arguments and independent
scratch. Its result reaches the original CHECKSIG caller in x10. -/
def RVVerdictThrough (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool) (next : State → Prop) : Prop :=
  RVProofThrough tx i input hash signature key method verdict fun _ _ g =>
    ProofRequest signature key g ∧ ∀ scratch, ∃ s y,
      ProofGrant scratch g s ∧ ProofReturned s y ∧ y.regs 10 = parseBit verdict ∧ next y

/-- The same caller and restored stack supply any further checked continuation. -/
theorem RVVerdictThrough.advance {P Q : State → Prop}
    (path : RVVerdictThrough tx i input hash signature key expected verdict P)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (more : ∀ {before a y},
      CheckSigCall (verifierMemory tx.body i input input.scriptSig.code.val hash)
        i input.scriptSig.code.val hash signature key before a →
      CheckSigCode a.mem → ProofHandler a y signature verdict → P y → Q y) :
    RVVerdictThrough tx i input hash signature key expected verdict Q := by
  apply RVProofThrough.advance path unlock
  rintro _ _ _ _ _ _ caller code _ _ _ entered ⟨request, run⟩
  refine ⟨request, fun scratch => ?_⟩
  obtain ⟨s, y, grant, ret, bit, prior⟩ := run scratch
  exact ⟨s, y, grant, ret, bit, more caller code (entered grant ret) prior⟩

/-- CHECKSIG has received the bit but has not yet pushed its result. -/
def RVLegacyVerdict (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool) : Prop :=
  RVVerdictThrough tx i input hash signature key method verdict fun _ => True

variable {method : UInt8}

/-- For each chosen scratch the explicit service gives the Script result
in the original handler after the four checked epilogues. -/
theorem rvLegacyVerdict (bounds : TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (single : Sighash.isSingle method.toUInt32 = true) (missing : tx.body.outputs.val.length ≤ i) :
    RVLegacyVerdict tx i input hash signature key method (scriptCheck .none coins i tx) := by
  have path := rvLegacyCrypto bounds ordered selected spent unlock locking size same passed
    last single missing
  apply RVProofThrough.advance path unlock
  intro _ _ _ _ _ _ _ _ request _ leave entered _
  refine ⟨request, fun scratch => ?_⟩
  obtain ⟨s, reply⟩ := request.grant scratch
  obtain ⟨y, ret⟩ := leave reply
  exact ⟨s, y, reply, ret, (entered reply ret).bit, trivial⟩

/-- The same handler result follows from the block weight bound. -/
theorem rvLegacyVerdict_of_weight {b : Block} (weight : b.WeightWithinLimit)
    (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (single : Sighash.isSingle method.toUInt32 = true) (missing : tx.body.outputs.val.length ≤ i) :
    RVLegacyVerdict tx i input hash signature key method (scriptCheck .none coins i tx) :=
  rvLegacyVerdict (TxLimits.of_weight weight member) ordered selected spent unlock locking size
    same passed last single missing

end BtcLean.Impl.ISA.Spend.KeyHashFixture
