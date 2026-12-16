import BtcLean.Impl.ISA.Spend.KeyHashLegacyWitnessX86
import BtcLean.Impl.ISA.Spend.KeyHashLegacyWitnessRV64
import BtcLean.Impl.ISA.RV64.VerifyKeyHashLegacyReached
import BtcLean.Impl.ISA.X86.VerifyUnlockLegacySingleReach

/-!
  # Four measured P2PKH digests for a missing SINGLE output

  All four callers use the same selected transaction, input, spent
  coin, unlocking pushes and hash type. The btcd verifier reaches
  the hash call only after parsing both operands. Core checks the
  key shape first and parses the full operands later.

  Checked claims:
  * With successful operand parsing, all four checked paths reach
    the digest return on a missing-output SINGLE signature.
  * Those paths admit concrete returns. The two btcd slices and both
    Core result pointers give the same 32 bytes as the legacy rule.
  * This stops at the hash returns, before signature verification.
-/

namespace BtcLean.Impl.ISA.Spend.KeyHashFixture

open BtcLean.Script BtcLean.Impl.Btcd.RiscV
open RV64.VerifySplitFixture.KeyHash (CheckSigThrough SingleReturned SinglePath HashPost
  AtSignatureHash CheckerResumed)
open X86.Verify.SequencePool.KeyHash (ComparedThrough LegacyHashReturn)

set_option maxRecDepth 65536

variable {i : Nat} {hash : List UInt8} {signature key : Token} {method : UInt8}
  {input : TxIn} {coin : Coin} {tx : Tx} {coins : List Coin} {verdict : Bool}

/-- All four caller paths reach their respective signing returns
with the selected operands and expected signature test. -/
def SingleDigests (tx : Tx) (i : Nat) (input : TxIn) (coin : Coin) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool) : Prop :=
  letI := Core.Legacy.caller tx i coin
  RVLegacySingle tx i input hash signature key method verdict ∧
  XLegacySingle tx i input hash signature key method verdict ∧
  CheckSigThrough input.scriptSig.code.val hash signature.data key.data
    (SingleReturned tx i coin hash signature.data key.data method verdict) ∧
  ComparedThrough input.scriptSig.code.val hash signature.data key.data
    (fun array ptr address _ target u => ∃ t d y,
      LegacyHashReturn tx i coin hash signature.data key.data ptr address array
        method target u t d y ∧ X86.Verify.SequencePool.KeyHash.returnedTest y = verdict)

/-- For two matching, parseable pushes with no output at the selected
SINGLE index, all four digest paths follow from the same block and
ordered spent coins. -/
theorem single_digests_four_of_weight {b : Block} (weight : b.WeightWithinLimit)
    (member : tx ∈ b.txs.val) (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (passed : keyParses key.data = true ∧ signatureParses signature.data.dropLast = true)
    (last : signature.data.getLast? = some method)
    (single : Sighash.isSingle method.toUInt32) (missing : tx.body.outputs.val.length ≤ i) :
    SingleDigests tx i input coin hash signature key method (scriptCheck .none coins i tx) := by
  have shape : HasKeyShape key.data := by
    by_contra bad
    have failed := keyParses_of_bad_shape bad
    rw [passed.1] at failed
    contradiction
  exact ⟨rvLegacySingle_of_weight weight member ordered selected spent seq pk size same
      passed last single missing,
    xLegacySingle_of_weight weight member ordered selected spent seq pk size same
      passed last single missing,
    RV64.VerifySplitFixture.KeyHash.reachSingle_of_weight weight member ordered selected
      spent seq pk size same shape last single missing,
    X86.Verify.SequencePool.KeyHash.reachLegacySingle_of_weight weight member ordered selected
      spent seq pk size same shape last single missing⟩

/-- At four checked hash returns, the actual slices on btcd and
result pointers on Core all contain the specified digest bytes.
The local signature tests on Core use those returned bytes. -/
def DigestReadbacks (tx : Tx) (i : Nat) (input : TxIn) (coin : Coin) (hash : List UInt8)
    (signature key : Token) (method : UInt8) (verdict : Bool) (digest : Hash256) : Prop :=
  let _ := Core.Legacy.caller tx i coin
  ∃ (rv : State) (x : X86.State) (rc : State) (xc : X86.State),
    RVSinglePath tx i input hash signature method rv ∧
    XSinglePath tx i input hash signature method x ∧
    (∃ ptr address array r q s entry,
      AtSignatureHash hash signature.data key.data ptr address array r q method s entry ∧
      SinglePath tx.body i method entry rc ∧ HashPost entry rc digest ∧
      CheckerResumed hash signature.data key.data ptr address array r q digest rc) ∧
    (∃ ptr address array v u t d,
      LegacyHashReturn tx i coin hash signature.data key.data ptr address array method v u t d xc) ∧
    ShaReply.argument rv.mem (rv.regs 10) (rv.regs 11) = digest.bytes ∧
    ShaReply.argument x.mem (x.regs 0) (x.regs 3) = digest.bytes ∧
    ShaReply.argument rc.mem (rc.regs 10) 32 = digest.bytes ∧
    ShaReply.argument xc.mem (xc.regs 0) 32 = digest.bytes ∧
    RV64.VerifySplitFixture.KeyHash.returnedTest rc = verdict ∧
    X86.Verify.SequencePool.KeyHash.returnedTest xc = verdict

/-- The four paths have concrete witnesses that return the same
legacy digest through their actual caller conventions. -/
theorem SingleDigests.witness
    (runs : SingleDigests tx i input coin hash signature key method verdict)
    (passed : keyParses key.data = true) :
    DigestReadbacks tx i input coin hash signature key method verdict
      (Sighash.legacy (keyHashCode hash signature.data) tx i method.toUInt32) := by
  let _ := Core.Legacy.caller tx i coin
  obtain ⟨r, x, c, d⟩ := runs
  obtain ⟨rv, ret, read⟩ := r.witness passed
  obtain ⟨xv, xret, xread⟩ := x.witness passed
  obtain ⟨ptr, address, array, _, l, m, _, s, entry, rc, _, _, _, _, call, path, post,
    resumed, check⟩ := CheckSigThrough.witness c
  obtain ⟨a, p, q, _, v, w, t, z, xc, other, test⟩ := ComparedThrough.witness d
  exact ⟨rv, xv, rc, xc, ret, xret,
    ⟨ptr, address, array, l.regs, m.regs, s, entry, call, path, post, resumed⟩,
    ⟨p, q, a, v, w, t, z, other⟩, read, xread, post.digest, other.digest, check, test⟩

/-- In the missing-output case all four checked returns contain
the legacy constant one in wire order. -/
theorem SingleDigests.one
    (runs : SingleDigests tx i input coin hash signature key method verdict)
    (passed : keyParses key.data = true) (single : Sighash.isSingle method.toUInt32)
    (missing : tx.body.outputs.val.length ≤ i) :
    DigestReadbacks tx i input coin hash signature key method verdict Sighash.one := by
  have returned := runs.witness passed
  rw [Sighash.legacy_single_bug _ _ single missing] at returned
  exact returned

end BtcLean.Impl.ISA.Spend.KeyHashFixture
