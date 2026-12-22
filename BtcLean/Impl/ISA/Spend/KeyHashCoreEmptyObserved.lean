import BtcLean.Impl.ISA.RV64.VerifyNullOutcome
import BtcLean.Impl.ISA.X86.VerifyNullPublic
import BtcLean.Impl.ISA.Spend.KeyHashEmptySignature

/-!
  # Both Core public returns for OP_0 and a public key

  The hash comparison determines the first failure. A mismatch reports
  EQUALVERIFY. A match consumes the empty signature and leaves a false
  item, which VerifyScript rejects before testing the witness.

  Checked claims:
  * Both Core calls return zero to their original callers.
  * Every permitted x86-64 comparison reply reaches the final decision.
  * The restored callers read error 11 on a mismatch and error 2 on a match.
-/

namespace BtcLean.Impl.ISA.Spend.FlaggedConstructors

open BtcLean.Script
open BtcLean.Impl.Btcd.RiscV (readLE)
open X86.Verify.SequencePool.KeyHash (flagMemory flagRegisters)

set_option maxRecDepth 65536

variable {tx : Tx} {block : BtcLean.Block} {coins : List Coin} {i : Nat}
  {input : TxIn} {coin : Coin} {hash : List UInt8} {key : Token} {flags : Flags}
  {rc : Btcd.RiscV.State} {xc : X86.State}

open X86.Verify.SequencePool.KeyHash.Backup
  (LoadedPair ReachedNullComparison NullThroughCompare NullOutcome)

/-- The two public Core returns share the selected transaction, input,
coin and flags. Their error words identify the same first failure. -/
structure CoreEmptySignatureObserved (flags : Flags) (tx : Tx) (i : Nat)
    (input : TxIn) (coin : Coin) (hash : List UInt8) (key : Token) (ok : Bool)
    (rc : Btcd.RiscV.State) (xc : X86.State) : Prop where
  /-- The selected OP_0 spend fails the independent Script check. -/
  rejected : ok = false
  /-- The RV64 path starts with the selected caller and ends at its return. -/
  rvReturn : RV64.VerifySplitFixture.Flagged.NullOutcome flags tx i input coin hash key rc
  /-- Every permitted comparison reply reaches the original x86-64 caller. -/
  xReplies :
    let raw := Core.Legacy.image tx.body i coin
    let empty := (tx.inputWitness i).isEmpty
    let _caller : Core.CallerMemory (BitVec 64) := ⟨Core.SequenceWitness.install raw empty⟩
    let sig := input.scriptSig.code.val
    let pk := coin.output.scriptPubKey.code.val
    NullThroughCompare flags (flagMemory raw empty sig pk) sig hash key.data
      fun origin target u => ∃ final, NullOutcome flags hash key.data origin target u final
  /-- The x86-64 path uses the same loaded caller through comparison and return. -/
  xReturn :
    let raw := Core.Legacy.image tx.body i coin
    let empty := (tx.inputWitness i).isEmpty
    let _caller : Core.CallerMemory (BitVec 64) := ⟨Core.SequenceWitness.install raw empty⟩
    let sig := input.scriptSig.code.val
    let pk := coin.output.scriptPubKey.code.val
    LoadedPair flags tx i input coin ∧
    ∃ origin target u,
      ReachedNullComparison flags (flagMemory raw empty sig pk) sig hash key.data origin target u ∧
      NullOutcome flags hash key.data origin target u xc
  /-- Both return addresses are the original public links. -/
  pc : rc.pc = 0x6200 ∧ xc.pc = 0x5000
  /-- Both callers recover their saved registers and x86-64 retains its TLS base. -/
  restored : RV64.GetOp.Restored (RV64.VerifySplitFixture.Flagged.registers flags) rc.regs ∧
    xc.fsBase = 0x6000 ∧ X86.GetOp.Restored (flagRegisters flags) xc.regs
  /-- Both full result registers contain zero. -/
  values : rc.regs 10 = 0 ∧ xc.regs 0 = 0
  /-- The hash match selects false evaluation or the earlier equality error. -/
  status : (readLE rc.mem 0x4000 4).truncate 32 =
      (readLE xc.mem (flagRegisters flags 9) 4).truncate 32 ∧
    (readLE rc.mem 0x4000 4).truncate 32 =
      (if Hash160.hash160 key.data = hash then 2 else 11 : BitVec 32)

/-- With OP_0 followed by one key push, the two Core callers see zero
and the same error on the selected input. -/
theorem agree_core_emptySignature_of_weight
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (push : EmptySignaturePush input.scriptSig.code.val key)
    (pk : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) :
    ∃ rc xc, CoreEmptySignatureObserved flags tx i input coin hash key
      (scriptCheck flags coins i tx) rc xc := by
  obtain ⟨rc, rpath, rpc, restore, a0, rstatus⟩ :=
    RV64.VerifySplitFixture.Flagged.existsNullReturn_of_weight flags weight member
      ordered selected spent push pk size
  let _caller : Core.CallerMemory (BitVec 64) :=
    ⟨Core.SequenceWitness.install (Core.Legacy.image tx.body i coin) (tx.inputWitness i).isEmpty⟩
  obtain ⟨_, _, replies⟩ :=
    X86.Verify.SequencePool.KeyHash.Backup.nullReturn_of_weight flags weight member
      ordered selected spent push pk size
  obtain ⟨loaded, origin, target, u, xc, reached, xpath, xpc, tls, regs, rax, xstatus⟩ :=
    X86.Verify.SequencePool.KeyHash.Backup.existsNullReturn_of_weight flags weight member
      ordered selected spent push pk size
  exact ⟨rc, xc, scriptCheck_keyHashEmptySignature flags ordered selected spent push pk size,
    rpath, replies, ⟨loaded, origin, target, u, reached, xpath⟩, ⟨rpc, xpc⟩, ⟨restore, tls, regs⟩,
    ⟨a0, rax⟩, rstatus.trans xstatus.symm, rstatus⟩

/-- The two result registers and both caller-owned status words give
the same Script verdict for the empty signature. -/
theorem CoreEmptySignatureObserved.abi {ok : Bool}
    (run : CoreEmptySignatureObserved flags tx i input coin hash key ok rc xc) :
    (rc.regs 10 == 1) = ok ∧ (xc.regs 0 == 1) = ok ∧
    ((readLE rc.mem 0x4000 4).truncate 32 == 0) = ok ∧
    ((readLE xc.mem (flagRegisters flags 9) 4).truncate 32 == 0) = ok := by
  rw [run.values.1, run.values.2, ← run.status.1, run.status.2, run.rejected]
  split <;> decide

end BtcLean.Impl.ISA.Spend.FlaggedConstructors
