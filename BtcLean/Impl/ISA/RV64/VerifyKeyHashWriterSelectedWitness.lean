import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterSelectedPath

/-!
  # The RV64 signing prefix before the selected script

  A predecessor contributes 36 outpoint bytes, the empty script
  length and four sequence bytes. The selected input contributes
  another 36 bytes before Core inspects the signing script.

  Checked claims:
  * The selected script starts after the count and 41i + 36 bytes.
  * A single allowed execution reaches that exact prefix.
  * The SHA state and both live indices belong to the same call.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access readable writable executable imageIndex)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)
open Core.Legacy (transaction HeaderAt caller)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {s t u v w : State}
variable {tx : Tx} {i : Nat} {coin : Coin} {input : TxIn} {signature key : Script.Token}
  {coins : List Coin} {b : BtcLean.Block} {hash : List UInt8} {method : UInt8}
  {P Q : State → State → Prop}
  {verdict : Bool}

open Core.Legacy (inputCount inputPrefix)
open BtcLean.Serialize


/-- Every record before the selected index adds exactly 41 bytes. -/
theorem before_length {body : TxBody} {j : Nat} {sig : List UInt8}
    (valid : i < body.inputs.val.length) (size : hash.length = 20) (early : j ≤ i) :
    (inputBytes body i j hash sig size).length = (inputPrefix body 1).length + 41 * j := by
  induction j with
  | zero =>
    rw [inputBytes, ← Core.Legacy.inputPrefix_eq valid, Nat.mul_zero, Nat.add_zero]
  | succ j ih =>
    rw [inputBytes_other valid size (by omega) (by omega), List.length_append,
      List.length_append, pointBytes_length, ih (by omega),
      show (CompactSize.encode 0).length = 1 from rfl,
      show (Codec.encode body.inputs.val[j].sequence).length = 4 from rfl]
    omega

/-- A concrete completion of all predecessor writes and the selected
outpoint retains the original selected checker arguments. -/
theorem SelectedThrough.witness {size : hash.length = 20}
    (h : SelectedThrough tx i coin input hash signature key size verdict P) :
    ∃ entry t : State, SelectedHash tx i coin hash signature.data 1 entry ∧
      localTest entry = verdict ∧ t.pc = coreRV64SignatureHashBase + 588 ∧
      InputCursor entry tx.body i i
        (pointBytes (inputBytes tx.body i i hash signature.data size) input) t ∧ P entry t := by
  obtain ⟨entry, _, _, _, _, origin, test, _, _, _, _, _, _, _, _, rows⟩ :=
    CountThrough.witness h
  obtain ⟨_, _, pair⟩ := rows.witness
  obtain ⟨_, _, _, _, _, second⟩ := WriteThrough.witness pair
  obtain ⟨_, t, _, _, _, back, live, answer⟩ := second.witness
  exact ⟨entry, t, origin, test, back, live, answer⟩

/-- The two indices agree at the selected script and the receiver
contains the real signing bytes through its outpoint. -/
theorem existsSelectedPoint_of_weight (weight : b.WeightWithinLimit) (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (shape : Spend.HasKeyShape key.data) (last : signature.data.getLast? = some 1) :
    let n := (inputPrefix tx.body 1).length + 41 * i + 36
    ∃ entry t : State, SelectedHash tx i coin hash signature.data 1 entry ∧
      localTest entry = Script.scriptCheck .none coins i tx ∧
      t.pc = coreRV64SignatureHashBase + 588 ∧ t.regs 22 = word i ∧
      t.regs 24 = word (104 * i) ∧ t.regs 27 = word i ∧
      readLE t.mem (context + 96) 8 = word n ∧ Core.Sha.Buffered t.mem context
        ((Script.Sighash.legacyPreimage (Spend.keyHashCode hash signature.data) tx.body i
          1).take n) := by
  intro n
  obtain ⟨valid, eq⟩ := List.getElem?_eq_some_iff.mp selected
  obtain ⟨entry, t, origin, test, pc, live, _⟩ :=
    (reachSelectedPoint_of_weight weight member ordered selected spent seq pk size same shape
      last).witness
  obtain ⟨_, _, _, _, _, _, _, _, _, walk, offset, chosen⟩ := live.regs
  have count := live.stream.count
  rw [pointBytes_length, before_length valid size le_rfl] at count
  rw [← eq] at live
  have signed := point_prefix size valid valid live
  rw [before_length valid size le_rfl] at signed
  exact ⟨entry, t, origin, test, pc, walk, offset, chosen, count, signed⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter
