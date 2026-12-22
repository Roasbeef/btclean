import BtcLean.Impl.ISA.X86.VerifySavedPairShapeMismatch
import BtcLean.Impl.ISA.X86.VerifySavedPairShapeWeight
import BtcLean.Impl.ISA.X86.VerifySavedPairDerWeight
import BtcLean.Impl.ISA.X86.VerifySavedPairMethodLaxPublic

/-!
  # The public decision for a selected two-push P2PKH input

  The order of the three early checks matters when more than
  one could fail. Share the same entry memory, transaction,
  flags and comparison state through the chosen branch.

  Checked claims:
  * The first failing check selects the concrete status code.
  * All branches return with the flagged Script decision in RAX.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.Btcd.RiscV (Word readLE)

set_option maxRecDepth 65536

variable {hash : List UInt8}

open BtcLean.Secp256k1
open Core.Legacy (image)

variable {tx : Tx} {i : Nat} {coin : Coin} {input : TxIn} {block : BtcLean.Block}
  {coins : List Coin} {left right : Script.Token}

open BtcLean.Impl.ISA.Core.SecpParse

variable {encode : Point → Vector UInt8 64} {sig : Nat → Nat → Vector UInt8 64}

/-- The hash and DERSIG checks take precedence over the result of
the signature and unexpected-witness checks. -/
def pairStatus (flags : Script.Flags) (hash signature key : List UInt8)
    (ok yes : Bool) : Word :=
  if Hash160.hash160 key ≠ hash then 11
  else if flags.derSig = true ∧ Der.isStrict signature.dropLast = false then 23
  else pushStatus ok yes

/-- The public return keeps the first rejection actually taken.
After a matching hash, an admissible signature encoding and a key
of supported shape, it keeps the method, digest, parser history
and actual AL returned to the checker. -/
def PairOutcome [Core.CallerMemory (BitVec 64)]
    (encode : Point → Vector UInt8 64) (sig : Nat → Nat → Vector UInt8 64)
    (w : LegacyScratch) (flags : Script.Flags) (tx : Tx) (i : Nat) (coin : Coin)
    (hash signature key : List UInt8) (size : hash.length = 20) (ptr address : Word)
    (origin target u final : State) (ok yes : Bool) : Prop :=
  if Hash160.hash160 key ≠ hash then
    yes = false ∧ MismatchReturn flags hash signature key ptr address origin target u final false
  else if flags.derSig = true ∧ Der.isStrict signature.dropLast = false then
    yes = false ∧ DerReturn flags hash signature key ptr address origin target u final false
  else
    (¬ Spend.HasKeyShape key ∧ ok = false ∧ yes = false ∧
      ShapeReturn flags hash signature key ptr address (Core.SequencePool.headers 4)
        origin target u final) ∨
    (Spend.HasKeyShape key ∧ ∃ method t d ret y k z,
      signature.getLast? = some method ∧
      DigestResult flags tx i coin hash signature key ptr address method size w
        origin target u t d ret y ∧
      ParserHistory encode sig signature key y k z ∧
      MethodResult flags tx i hash signature key method origin y z ∧
      z.pc = coreAMD64CheckECDSASignatureBase + 432 ∧ z.regs 4 = checkerSP ∧
      (z.regs 0).truncate 8 = (if ok then 1 else 0) ∧
      VerifiedReturn flags hash signature key ptr address origin target u z final ok yes)

/-- Every selected two-push P2PKH spend has a finite execution from
the loaded transaction through comparison to the restored public
caller. RAX gives the flagged Script decision and the status names
the first failing check or reports success. -/
theorem existsPairReturn_of_weight (flags : Script.Flags)
    (valid : flags.witness = true → flags.p2sh = true)
    (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [left, right])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20)
    (rep : Faithful encode sig) (w : LegacyScratch) :
    let _supplied : Core.CallerMemory (BitVec 64) :=
      ⟨Core.SequenceWitness.install (image tx.body i coin) (tx.inputWitness i).isEmpty⟩
    LoadedPair flags tx i input coin ∧
      ∃ ptr address origin target u final,
        ReachedComparison flags
          (flagMemory (image tx.body i coin) (tx.inputWitness i).isEmpty
            input.scriptSig.code.val coin.output.scriptPubKey.code.val)
          input.scriptSig.code.val hash left.data right.data ptr address origin target u ∧
        PairOutcome encode sig w flags tx i coin hash left.data right.data size
          ptr address origin target u final
          (Script.scriptCheck .none coins i tx) (Script.scriptCheck flags coins i tx) ∧
        final.pc = 0x5000 ∧ final.fsBase = 0x6000 ∧
        GetOp.Restored (flagRegisters flags) final.regs ∧
        final.regs 0 = Verify.answer (Script.scriptCheck flags coins i tx) ∧
        (readLE final.mem (flagRegisters flags 9) 4).truncate 32 =
          (pairStatus flags hash left.data right.data (Script.scriptCheck .none coins i tx)
            (Script.scriptCheck flags coins i tx)).truncate 32 := by
  intro supplied
  by_cases wrong : Hash160.hash160 right.data ≠ hash
  · obtain ⟨loaded, rejected, ptr, address, origin, target, u, final, reached, path, answer⟩ :=
      existsReachedCommitment_of_weight flags weight member ordered selected spent seq pk
        size wrong
    rw [rejected, pairStatus, ite_eq_left wrong]
    refine ⟨loaded, ptr, address, origin, target, u, final, reached, ?_, answer⟩
    rw [PairOutcome, ite_eq_left wrong]
    exact ⟨rfl, path⟩
  have same := not_not.mp wrong
  by_cases bad : flags.derSig = true ∧ Der.isStrict left.data.dropLast = false
  · obtain ⟨loaded, rejected, ptr, address, origin, target, u, final, reached, path, answer⟩ :=
      existsReachedDer_of_weight flags weight member ordered selected spent seq pk
        size same bad.1 bad.2
    rw [rejected, pairStatus, ite_eq_right wrong, ite_eq_left bad]
    refine ⟨loaded, ptr, address, origin, target, u, final, reached, ?_, answer⟩
    rw [PairOutcome, ite_eq_right wrong, ite_eq_left bad]
    exact ⟨rfl, path⟩
  have strict : flags.derSig = true → Der.isStrict left.data.dropLast = true :=
    fun on => Bool.eq_true_of_not_eq_false fun off => bad ⟨on, off⟩
  rw [pairStatus, ite_eq_right wrong, ite_eq_right bad]
  by_cases good : Spend.HasKeyShape right.data
  · obtain ⟨loaded, ptr, address, origin, target, u, method, t, d, ret, y, k, z, final,
        reached, last, digest, trace, result, site, rsp, al, path, answer⟩ :=
      existsSignatureReturn_of_weight flags valid weight member ordered selected spent seq pk
        size same strict good rep w
    refine ⟨loaded, ptr, address, origin, target, u, final, reached, ?_, answer⟩
    rw [PairOutcome, ite_eq_right wrong, ite_eq_right bad]
    exact .inr ⟨good, method, t, d, ret, y, k, z, last, digest, trace, result, site, rsp, al,
      path⟩
  obtain ⟨clear, rejected, loaded, ptr, address, origin, target, u, final, reached,
      path, answer⟩ :=
    existsReachedShape_of_weight flags weight member ordered selected spent seq pk size same
      strict good
  rw [clear, rejected]
  refine ⟨loaded, ptr, address, origin, target, u, final, reached, ?_, answer⟩
  rw [PairOutcome, ite_eq_right wrong, ite_eq_right bad]
  exact .inl ⟨good, rfl, rfl, path⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
