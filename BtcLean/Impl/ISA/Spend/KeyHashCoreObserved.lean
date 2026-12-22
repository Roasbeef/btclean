import BtcLean.Impl.ISA.RV64.VerifyBackupPairPublic
import BtcLean.Impl.ISA.X86.VerifySavedPairShapePublic

/-!
  # Both Core public results for a two-push P2PKH spend

  Checked claims:
  * The two loaded callers refer to the same selected transaction input and coin.
  * Both public result registers agree with Script.
  * Both error words report the same first failure, including the witness check.
-/

namespace BtcLean.Impl.ISA.Spend.FlaggedConstructors

open BtcLean.Script BtcLean.Secp256k1
open BtcLean.Impl.Btcd.RiscV (readLE)
open X86.Verify.SequencePool.KeyHash (flagMemory flagRegisters LegacyScratch)
open X86.Verify.SequencePool.KeyHash.Backup (LoadedPair ReachedComparison)
open Core.SecpParse (Faithful)

set_option maxRecDepth 65536

variable {tx : Tx} {block : BtcLean.Block} {coins : List Coin} {i : Nat}
  {input : TxIn} {coin : Coin} {hash : List UInt8} {signature key : Token}
  {flags : Flags} {encode : Point → Vector UInt8 64}
  {compact : Nat → Nat → Vector UInt8 64}

/-- Both Core machines follow the selected input to their original
caller. Their status words name the same first failure. -/
structure CoreKeyHashObserved (encode : Point → Vector UInt8 64)
    (compact : Nat → Nat → Vector UInt8 64) (w : LegacyScratch)
    (flags : Flags) (tx : Tx) (i : Nat) (input : TxIn) (coin : Coin)
    (hash : List UInt8) (signature key : Token) (size : hash.length = 20) (plain ok : Bool)
    (rc : Btcd.RiscV.State) (xc : X86.State) : Prop where
  /-- The RV64 branch includes the original image, checked path and public return. -/
  rvReturn : RV64.VerifySplitFixture.Flagged.PairOutcome encode compact flags tx i input coin
    hash signature key plain ok rc
  /-- The x86-64 comparison and the public return share the actual caller memory. -/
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
      X86.Verify.SequencePool.KeyHash.Backup.PairOutcome encode compact w flags tx i coin
        hash signature.data key.data size ptr address s target u xc plain ok
  /-- Both return PCs name the original public callers. -/
  pc : rc.pc = 0x6200 ∧ xc.pc = 0x5000
  /-- The callee-saved registers and the x86-64 TLS base survive. -/
  restored : RV64.GetOp.Restored (RV64.VerifySplitFixture.Flagged.registers flags) rc.regs ∧
    xc.fsBase = 0x6000 ∧ X86.GetOp.Restored (flagRegisters flags) xc.regs
  /-- The complete RV64 and x86-64 return registers encode the same decision. -/
  values : rc.regs 10 = (if ok then 1 else 0) ∧ xc.regs 0 = (if ok then 1 else 0)
  /-- The caller's error words agree on the exact reason for rejection or success. -/
  status : (readLE rc.mem 0x4000 4).truncate 32 =
      (readLE xc.mem (flagRegisters flags 9) 4).truncate 32 ∧
    (readLE rc.mem 0x4000 4).truncate 32 =
      (RV64.VerifySplitFixture.Flagged.pairStatus flags hash signature.data key.data
        plain ok).truncate 32

/-- For every represented two-push P2PKH spend, both Core returns
carry the flagged verdict and agree on the status of the first failed check. -/
theorem agree_core_keyHash_of_weight
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (combo : flags.witness = true → flags.p2sh = true)
    (rep : Faithful encode compact) (w : LegacyScratch) :
    ∃ rc xc, CoreKeyHashObserved encode compact w flags tx i input coin hash signature key size
      (scriptCheck .none coins i tx) (scriptCheck flags coins i tx) rc xc := by
  obtain ⟨rc, rpath, rpc, restored, a0, rstatus⟩ :=
    RV64.VerifySplitFixture.Flagged.existsPairReturn_of_weight flags combo weight member
      ordered selected spent seq pk size rep
  let _caller : Core.CallerMemory (BitVec 64) :=
    ⟨Core.SequenceWitness.install (Core.Legacy.image tx.body i coin) (tx.inputWitness i).isEmpty⟩
  obtain ⟨loaded, ptr, address, s, target, u, xc, reached, xpath, xpc, tls, regs, rax, xstatus⟩ :=
    X86.Verify.SequencePool.KeyHash.Backup.existsPairReturn_of_weight flags combo weight member
      ordered selected spent seq pk size rep w
  exact ⟨rc, xc, rpath, ⟨loaded, ptr, address, s, target, u, reached, xpath⟩, ⟨rpc, xpc⟩,
    ⟨restored, tls, regs⟩, ⟨a0, rax⟩, rstatus.trans xstatus.symm, rstatus⟩

end BtcLean.Impl.ISA.Spend.FlaggedConstructors
