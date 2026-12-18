import BtcLean.Impl.ISA.RV64.VerifyUnlockFlagPreserved
import BtcLean.Impl.ISA.Spend.KeyHash

/-!
  # The selected P2PKH input at RV64 VerifyScript +224

  The first call uses the same checker and script arguments as the
  transaction readback. This result ends before the conditional
  P2SH stack copy.

  Checked claims:
  * Both payloads, witness emptiness, flags, transaction and input index survive the first call.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open Tokenizer (word)
open Verify
open VerifyWitness (sp low fill away)
open VerifySequencePool (permissions respond)
open VerifySequenceFixture (regs live frames range kept bounded parts)
open EngineWitness (Segment)
open BtcLean.Script (Flags)

set_option maxRecDepth 65536

variable {sig pk : List UInt8} {flags : Flags} {m : Memory} {empty : Bool}
  {r : Nat → Word} {s t u v : State} {tokens : List Script.Token}

open Core.Legacy (image)

variable {tx : Tx} {i : Nat} {input : TxIn} {coin : Coin} {hash : List UInt8}
  {block : BtcLean.Block} {signature key : Script.Token}

/-- In a transaction inside a block of bounded weight, the two
P2PKH pushes return with their original bytes in order and with
the same flags, witness emptiness, transaction and index. -/
theorem first_of_weight (flags : Flags) (weight : block.WeightWithinLimit)
    (member : tx ∈ block.txs.val) (selected : tx.body.inputs.val[i]? = some input)
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (lock : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) :
    let raw := image tx.body i coin
    let empty := (tx.inputWitness i).isEmpty
    let sig := input.scriptSig.code.val
    let pk := coin.output.scriptPubKey.code.val
    let r := registers flags
    let caller : Core.CallerMemory (BitVec 64) := ⟨Core.SequenceWitness.install raw empty⟩
    Core.Legacy.Loader.Reads (initial raw empty sig pk) tx i input coin (r 10) (r 11) (r 14) ∧
    ∃ array capacity ptr address t,
      Unlocked (supplied := caller) flags sig pk [signature, key] array capacity
        [(ptr, signature.data), (address, key.data)] t ∧
      t.pc = coreRV64VerifyScriptBase + 224 ∧ t.regs 10 = 1 ∧
      t.regs 9 = (Spend.coreFlagWord flags).zeroExtend 64 ∧
      WitnessView permissions t.mem (t.regs 18) empty ∧
      Core.Legacy.Readback.body t.mem (readLE t.mem (r 14 + 8) 8) = tx.body ∧
      (readLE t.mem (r 14 + 20) 4).toNat = i ∧
      Core.Output.Holds t.mem array ptr (ptr + word signature.data.length) signature.data ∧
      Core.Output.Holds t.mem (array + 24) address
        (address + word key.data.length) key.data := by
  intro raw empty sig pk r caller
  have limits := Spend.TxLimits.of_weight weight member
  have small : pk.length ≤ 10000 := by
    unfold pk
    rw [lock, Spend.keyHashLength size]
    decide
  have load := entry raw empty flags (seq.pairLength.trans (by decide)) small
  obtain ⟨array, capacity, ptr, address, t, run⟩ := pair flags seq small
  obtain ⟨pc, success, word, _, left, right⟩ := run.observed
  have view := run.witnessView (witness raw empty flags sig small).2.2.2
  have keep : Tokenizer.Keeps Core.Legacy.region raw t.mem :=
    fun a ha => (run.keeps a ha).trans (load.keep a ha)
  obtain ⟨args, fields⟩ := Core.Legacy.fields limits selected keep
  obtain ⟨read, index⟩ := Core.Legacy.Readback.readChecker (tx := tx) args fields limits
    (List.getElem?_eq_some_iff.mp selected).choose
  exact ⟨load.reads limits selected, array, capacity, ptr, address, t, run,
    pc, success, word, view, read, index, left, right⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
