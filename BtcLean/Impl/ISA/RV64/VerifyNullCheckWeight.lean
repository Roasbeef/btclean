import BtcLean.Impl.ISA.RV64.VerifyNullSelectedCheckSig
import BtcLean.Impl.ISA.RV64.VerifyNullResultReturned
import BtcLean.Impl.ISA.Spend.KeyHashEmptySignature

/-!
  # The selected RV64 CHECKSIG return after OP_0

  Checked claims:
  * A matching key leads to a checked false return with the original caller restored.
  * The public verdict agrees with Script for every permitted hash and comparison response.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.SpendImages
open VerifyWitness (sp)
open VerifySequencePool (permissions)
open Verify
open BtcLean.Script (Flags)

set_option maxRecDepth 65536

variable {s t v w out result : State} {sig hash : List UInt8} {flags : Flags}
  {array fresh : Word}
open Core.Legacy (image)
variable {tx : Tx} {i : Nat} {input : TxIn} {coin : Coin} {coins : List Coin}
  {key : Script.Token} {block : BtcLean.Block}

/-- The caller sees the interpreter consume the empty signature and
return a false item on every path through the digest and comparison.
Each continuation records the original transaction and witness. -/
def NullRejectsSignature (flags : Flags) (tx : Tx) (i : Nat) (input : TxIn) (coin : Coin)
    (hash : List UInt8) (key : Script.Token) (verdict : Bool) : Prop :=
  let raw := image tx.body i coin
  let empty := (tx.inputWitness i).isEmpty
  let sig := input.scriptSig.code.val
  let pk := coin.output.scriptPubKey.code.val
  let r := registers flags
  let _caller : Core.CallerMemory (BitVec 64) := ⟨Core.SequenceWitness.install raw empty⟩
  Core.Legacy.Loader.Reads (initial raw empty sig pk) tx i input coin (r 10) (r 11) (r 14) ∧
  ∃ array fresh s t,
    NullHashEntry flags sig hash key array fresh s t ∧
    NullCheckSigThrough flags sig hash key array fresh s t (fun _ w v =>
      v.pc = EvalImages.coreRV64EvalScriptBase + 2240 ∧
      NullReturnState flags key.data s v.mem ∧
      readLE v.mem (child sp + 56) 8 = (Spend.coreFlagWord flags).zeroExtend 64 ∧
      readLE v.mem (sp + 8) 8 = (if flags.p2sh then 1 else 0) ∧
      SavedNullPair flags v.mem key.data ∧
      WitnessView permissions v.mem (s.regs 18) empty ∧
      Core.Legacy.Readback.body v.mem (readLE v.mem (r 14 + 8) 8) = tx.body ∧
      (readLE v.mem (r 14 + 20) 4).toNat = i ∧
      ∃ back out result, NullResult flags hash key.data array s w v back empty ∧
        NullResultExit flags hash key.data s back out empty ∧
        NullResultReturned flags key.data out result ∧
        (result.regs 10 != 0) = verdict)

/-- If the key matches, CHECKSIG rejects the empty signature. For every
admitted service response the public RV64 return agrees with Script
and the caller reads error 2. -/
theorem nullRejectSignature_of_weight (flags : Flags) (weight : block.WeightWithinLimit)
    (member : tx ∈ block.txs.val) (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.EmptySignaturePush input.scriptSig.code.val key)
    (lock : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (eq : Hash160.hash160 key.data = hash) :
    Script.scriptCheck flags coins i tx = false ∧
      NullRejectsSignature flags tx i input coin hash key
        (Script.scriptCheck flags coins i tx) := by
  let _caller : Core.CallerMemory (BitVec 64) :=
    ⟨Core.SequenceWitness.install (image tx.body i coin) (tx.inputWitness i).isEmpty⟩
  have reject := Spend.scriptCheck_keyHashEmptySignature flags ordered selected spent seq lock size
  obtain ⟨loaded, array, fresh, s, t, entry, path⟩ :=
    nullCheckSig_of_weight flags weight member selected seq lock size eq
  refine ⟨reject, loaded, array, fresh, s, t, entry, ?_⟩
  apply path.extend
  rintro _ w v _ pub start ⟨pc, saved, word, bit, copy, view, read, index⟩
  obtain ⟨back, helper⟩ := entry.result seq size pub start view
  have arr := (entry.layout seq).1
  subst array
  obtain ⟨pos, bound⟩ := seq.bounds
  obtain ⟨_, depth⟩ := helper.depth size pos bound
  obtain ⟨out, leave⟩ := depth.exit bound size
  obtain ⟨result, returned⟩ := leave.finishFalse size bound
  refine ⟨pc, saved, word, bit, copy, view, read, index, back, out, result,
    helper, leave, returned, ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, no, _⟩ := returned
  rw [no, reject]
  rfl

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
