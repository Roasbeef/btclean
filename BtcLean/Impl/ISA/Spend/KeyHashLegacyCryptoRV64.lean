import BtcLean.Impl.ISA.RV64.EngineWitnessProofInputs
import BtcLean.Impl.ISA.Spend.KeyHashLegacySingleRV64

/-!
  # RV64 exceptional digest to the linked signature primitive

  Checked claims:
  * The checked dispatch reaches ECDSAVerify with the actual public
    key, DER prefix and exceptional digest under each allocation choice.
  * Evaluating the independent primitive on those three memory slices
    agrees with the selected Script result.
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

/-- The checker dispatch extends the same digest call and all three independent
choices of stack contents, preserving the active helper entry. -/
def RVProofThrough (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (expected : UInt8) (verdict : Bool)
    (next : State → State → State → Prop) : Prop :=
  RVLegacyThrough tx i input hash signature key verdict fun j =>
    ∃ k l, PatternCall j k ∧ PatternRequest signature.data k l ∧
    ∀ scratch, ∃ u v w y z f g,
      PatternAllocation scratch signature.data l u ∧ PatternFilled j signature.data u v ∧
      PatternMove j signature.data v w ∧ PatternCopy signature.data w y ∧
      PatternOutput j signature.data y z ∧ PatternFind hash signature.data z f ∧
      findAndDelete (ShaReply.argument f.mem (f.regs 10) (f.regs 11))
        (ShaReply.argument f.mem (f.regs 13) (f.regs 14)) = keyHashCode hash signature.data ∧
      FindRequest f g ∧
      ∀ privateStack, ∃ b s, FindAllocation privateStack g b ∧
        RV64.CheckedTrace permissions b s ∧ s.mem = b.mem ∧
        FindAt hash signature.data 0 0 [] false s ∧
        ∃ t, RemovalResult hash signature.data j s t ∧
          ∃ method a, signature.data.getLast? = some method ∧
            LegacyHashAt (verifierMemory tx.body i input input.scriptSig.code.val hash)
              tx.body i hash signature.data method j t a ∧ method = expected ∧
            ∃ cut request, SigningCut a cut 84 ∧ SingleRequest cut request ∧
              ∀ third, ∃ out c, SingleGrant third request out ∧ SingleReturned a out c ∧
                ShaReply.argument c.mem (c.regs 10) (c.regs 11) =
                  (Sighash.legacy (keyHashCode hash signature.data) tx i expected.toUInt32).bytes ∧
                ∃ g, ProofAt j c g ∧ proofVerdict g = verdict ∧ next j c g

/-- A continuation can recover the exact original selected caller, verifier
and removal arguments, including the checked cache and occupied slots. -/
theorem RVLegacyThrough.withOrigin {verdict : Bool} {P Q : State → Prop}
    (path : RVLegacyThrough tx i input hash signature key verdict P)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (more : ∀ {a t x j method},
      let m := verifierMemory tx.body i input input.scriptSig.code.val hash
      ProofOrigin m i signature key method a t j →
      RemovalCall m hash signature t x j →
      LegacyVerifier.At x.mem (x.regs 10 - 8) tx.body i hash signature.data key.data method →
      LegacyVerifier.digest x.mem (x.regs 10 - 8) =
        Sighash.legacy (keyHashCode hash signature.data) tx i method.toUInt32 →
      verdict = Ecdsa.verifyEncoded false (TxRead.slice x.mem (x.regs 10 + 56))
        (TxRead.slice x.mem (x.regs 10 + 32)) (LegacyVerifier.digest x.mem (x.regs 10 - 8)).bytes →
      P j → Q j) :
    RVLegacyThrough tx i input hash signature key verdict Q := by
  obtain ⟨first, flags, pk, len, cap, bytes, trace⟩ := path
  refine ⟨first, flags, pk, len, cap, bytes, ?_⟩
  apply CheckSigThroughIn.continueWith trace
  rintro _ a caller _ ⟨s, t, u, out, method, entry, run⟩
  refine ⟨s, t, u, out, method, entry, run.continueWith ?_⟩
  rintro v ⟨w, y, b, d, z, r, x, j, done, choice, back, built, copy, route, ok, call, arg,
    step, now, code, digest, reached, deletion, result, rest⟩
  have origin := reached.origin step route copy built back choice done entry.encoding.parser
    ok caller unlock
  exact ⟨w, y, b, d, z, r, x, j, done, choice, back, built, copy, route, ok, call, arg,
    step, now, code, digest, reached, deletion, result,
    more origin reached now digest result rest⟩

/-- This result stops at the linked ECDSA primitive before its modeled response. -/
def RVLegacyCrypto (tx : Tx) (i : Nat) (input : TxIn) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool) : Prop :=
  RVProofThrough tx i input hash signature key method verdict fun _ _ _ => True

variable {method : UInt8}

/-- The three measured verification arguments agree with the independent
Script check on the missing-output SINGLE branch. -/
theorem rvLegacyCrypto (bounds : TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (single : Sighash.isSingle method.toUInt32 = true) (missing : tx.body.outputs.val.length ≤ i) :
    RVLegacyCrypto tx i input hash signature key method (scriptCheck .none coins i tx) := by
  have first := rvLegacySingle bounds ordered selected spent unlock locking size same passed
    last single missing
  apply RVLegacyThrough.withOrigin first unlock
  rintro _ _ _ _ before _ origin rem actual digest verdict ⟨k, l, start, ask, go⟩
  have eq := Option.some.inj (actual.last.symm.trans last)
  subst before
  refine ⟨k, l, start, ask, ?_⟩
  intro scratch
  obtain ⟨u, v, w, y, z, f, g, grant, fill, move, copy, result, find, code, req, again⟩ :=
    go scratch
  refine ⟨u, v, w, y, z, f, g, grant, fill, move, copy, result, find, code, req, ?_⟩
  intro privateStack
  obtain ⟨b, s, alloc, trace, mem, scan, t, removal, kind, a, raw, call, eq,
    cut, request, branch, live, reply⟩ := again privateStack
  subst kind
  refine ⟨b, s, alloc, trace, mem, scan, t, removal, method, a, raw, call, rfl, cut, request,
    branch, live, ?_⟩
  intro third
  obtain ⟨out, c, answer, ret, bytes⟩ := reply third
  have images := proofInstalled (List.getElem?_eq_some_iff.mp selected).choose
    (bounds.inputs.trans (by decide)) unlock size input
  obtain ⟨d, entered⟩ := ret.present call removal origin rem images
  exact ⟨out, c, answer, ret, bytes, d, entered, entered.agrees origin ret actual
    (bytes.trans (congrArg Hash256.bytes digest.symm)) verdict, trivial⟩

/-- Block weight supplies the same bounds through both dispatchers. -/
theorem rvLegacyCrypto_of_weight {b : Block} (weight : b.WeightWithinLimit)
    (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (unlock : PushSequence input.scriptSig.code.val [signature, key])
    (locking : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (single : Sighash.isSingle method.toUInt32 = true) (missing : tx.body.outputs.val.length ≤ i) :
    RVLegacyCrypto tx i input hash signature key method (scriptCheck .none coins i tx) :=
  rvLegacyCrypto (TxLimits.of_weight weight member) ordered selected spent unlock locking size
    same passed last single missing

end BtcLean.Impl.ISA.Spend.KeyHashFixture
