import BtcLean.Impl.ISA.RV64.VerifyBackupDerWitness
import BtcLean.Impl.ISA.X86.VerifySavedPairDerWeight

/-!
  # The two Core returns on a malformed P2PKH signature

  Both loaders receive the same selected transaction, locking script,
  optional witness and consensus flags. The matching key reaches the
  signature check. Strict encoding fails before either ECDSA call.

  Checked claims:
  * Both linked Core verifiers reject for every admitted service response.
  * Both executions have a concrete return with the SIG_DER code.
  * The two public result registers agree with the selected Script verdict.
-/

namespace BtcLean.Impl.ISA.Spend.FlaggedConstructors

open BtcLean.Script

set_option maxRecDepth 65536

variable {tx : Tx} {block : BtcLean.Block} {coins : List Coin} {i : Nat}
  {input : TxIn} {coin : Coin} {hash : List UInt8} {signature key : Token}
  {flags : Flags}

open BtcLean.Impl.Btcd.RiscV (readLE)
open RV64.VerifySplitFixture.Flagged (ReturnedEncoding)
open X86.Verify.SequencePool.KeyHash (flagMemory flagRegisters)
open X86.Verify.SequencePool.KeyHash.Backup (LoadedPair ReachedComparison DerReturn)

open BtcLean.Secp256k1

/-- Both Core executions keep every service quantifier and use the
same flags and witness from the selected input. -/
def CoreDer (flags : Flags) (tx : Tx) (i : Nat) (input : TxIn) (coin : Coin)
    (hash : List UInt8) (signature key : Token) (ok : Bool) : Prop :=
  RV64.VerifySplitFixture.Flagged.RejectsEncoding flags tx i input coin hash signature key ok ∧
  LoadedPair flags tx i input coin ∧
  X86.Verify.SequencePool.KeyHash.Backup.RejectsDer
    (Core.Legacy.image tx.body i coin) (tx.inputWitness i).isEmpty flags
    input.scriptSig.code.val coin.output.scriptPubKey.code.val hash signature.data key.data ok

/-- The two reached comparisons lead to public Core returns with the
original registers restored, zero verdicts and SIG_DER status words. -/
structure CoreDerObserved (flags : Flags) (tx : Tx) (i : Nat) (input : TxIn) (coin : Coin)
    (hash : List UInt8) (signature key : Token) (ok : Bool)
    (rc : Btcd.RiscV.State) (xc : X86.State) : Prop where
  /-- The RV64 comparison leads to the reader release and a public return. -/
  rvReturn : ReturnedEncoding flags tx i input coin hash signature key rc
  /-- The x86-64 loader and reached comparison lead to the same public rejection. -/
  xReturn :
    let raw := Core.Legacy.image tx.body i coin
    let empty := (tx.inputWitness i).isEmpty
    let _caller : Core.CallerMemory (BitVec 64) := ⟨Core.SequenceWitness.install raw empty⟩
    let sig := input.scriptSig.code.val
    let pk := coin.output.scriptPubKey.code.val
    LoadedPair flags tx i input coin ∧
    ∃ ptr address s target u,
      ReachedComparison flags (flagMemory raw empty sig pk) sig hash signature.data key.data
        ptr address s target u ∧
      DerReturn flags hash signature.data key.data ptr address s target u xc ok
  /-- Both return PCs name the original public callers. -/
  pc : rc.pc = 0x6200 ∧ xc.pc = 0x5000
  /-- The Core callee-saved registers and x86-64 TLS base survive. -/
  restored : RV64.GetOp.Restored (RV64.VerifySplitFixture.Flagged.registers flags) rc.regs ∧
    xc.fsBase = 0x6000 ∧ X86.GetOp.Restored (flagRegisters flags) xc.regs
  /-- Both Core result registers contain zero and report the given verdict. -/
  values : rc.regs 10 = 0 ∧ xc.regs 0 = 0 ∧ (rc.regs 10 != 0) = ok ∧ (xc.regs 0 != 0) = ok
  /-- Both Core status slots contain the SIG_DER error. -/
  status : (readLE rc.mem 0x4000 4).truncate 32 = 23 ∧
    (readLE xc.mem (X86.Verify.SequencePool.registers 9) 4).truncate 32 = 23

/-- With a matching key and a non-strict signature body, DERSIG makes
Script and both Core binaries reject the same selected input. -/
theorem agree_der_core_of_weight (flags : Flags) (weight : block.WeightWithinLimit)
    (member : tx ∈ block.txs.val) (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (eq : Hash160.hash160 key.data = hash)
    (enabled : flags.derSig = true) (malformed : Der.isStrict signature.data.dropLast = false) :
    scriptCheck flags coins i tx = false ∧
    CoreDer flags tx i input coin hash signature key (scriptCheck flags coins i tx) ∧
    ∃ rc xc, CoreDerObserved flags tx i input coin hash signature key
      (scriptCheck flags coins i tx) rc xc := by
  obtain ⟨no, rvPath, rc, path, prc, rs, r0, re⟩ :=
    RV64.VerifySplitFixture.Flagged.derReturned_of_weight flags weight member ordered selected
      spent seq pk size eq enabled malformed
  obtain ⟨loaded, _, xPath⟩ :=
    X86.Verify.SequencePool.KeyHash.Backup.rejectDer_of_weight flags weight member ordered
      selected spent seq pk size eq enabled malformed
  refine ⟨no, ⟨rvPath, loaded, xPath⟩, ?_⟩
  rw [no] at xPath ⊢
  obtain ⟨p, a, t, target, w, xc, reached, result, pxc, tls, xs, x0, xe⟩ := xPath.reached
  refine ⟨rc, xc, path, ⟨loaded, p, a, t, target, w, reached, result⟩,
    ⟨prc, pxc⟩, ⟨rs, tls, xs⟩, ⟨r0, x0, ?_⟩, re, xe⟩
  rw [r0, x0]
  decide

end BtcLean.Impl.ISA.Spend.FlaggedConstructors
