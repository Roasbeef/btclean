import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterRows
import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterCountWitness

/-!
  # The selected P2PKH input in the RV64 signing loop

  Input zero is selected only when the prefix of other rows is
  empty. At any selected index Core first writes each preceding
  row with an empty script, then the selected outpoint itself.

  Checked claims:
  * A weighted input reaches the selected script test at +588.
  * The loop index, byte stride and selected index agree there.
  * All earlier calls retain their own scratch and return choices.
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


/-- After the count, execute the predecessor interval and write
the outpoint of the originally selected input. -/
def SelectedThrough (tx : Tx) (i : Nat) (coin : Coin) (input : TxIn)
    (hash : List UInt8) (signature key : Script.Token) (size : hash.length = 20)
    (verdict : Bool) (next : State → State → Prop) : Prop :=
  let before := inputBytes tx.body i i hash signature.data size
  CountThrough tx i coin input hash signature key 1 verdict fun entry out =>
    ∃ start, CheckedTrace permissions out start ∧
      AtRow entry tx.body i 0 (inputBytes tx.body i 0 hash signature.data size) start ∧
      RowsThrough tx.body i hash signature.data size 0 i start fun current =>
        AtRow entry tx.body i i before current ∧ PointThrough before input current fun test =>
          test.pc = coreRV64SignatureHashBase + 588 ∧
          InputCursor entry tx.body i i (pointBytes before input) test ∧ next entry test

/-- Every matching ordinary spend signing all inputs reaches the
selected script test with its selected outpoint already written. -/
theorem reachSelectedPoint_of_weight (weight : b.WeightWithinLimit) (member : tx ∈ b.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (same : Hash160.hash160 key.data = hash)
    (shape : Spend.HasKeyShape key.data) (last : signature.data.getLast? = some 1) :
    SelectedThrough tx i coin input hash signature key size
      (Script.scriptCheck .none coins i tx) (fun _ _ => True) := by
  let supplied := caller tx i coin
  have limits := Spend.TxLimits.of_weight weight member
  obtain ⟨valid, eq⟩ := List.getElem?_eq_some_iff.mp selected
  apply (reachCount_of_weight weight member ordered selected spent seq pk size same shape
    last (fun h => (by decide : ¬ Script.Sighash.isSingle (1 : UInt8).toUInt32) h.1)).extend
  intro ptr address array r q v entry out hashCall _ ready _
  have image := hashCall.memory.inputs.image
  have guard := hashCall.memory.inputs.guard
  obtain ⟨start, path, pc, cursor⟩ := ready.beginAll image size valid signature.data
  have first : AtRow entry tx.body i 0 (inputBytes tx.body i 0 hash signature.data size)
      start := ⟨by rw [ite_eq_left (Nat.zero_lt_of_lt valid)]; exact pc, cursor⟩
  refine ⟨start, path, first, (first.walk (n := i) image guard limits selected
    (by omega) (by intros; omega)).extend ?_⟩
  intro current atIndex
  rw [Nat.zero_add] at atIndex
  refine ⟨atIndex, ?_⟩
  have position := atIndex.1
  rw [ite_eq_left valid] at position
  have pair := atIndex.2.writePoint size image limits selected valid position
  dsimp only at pair
  rw [eq] at pair
  exact pair.extend fun h => ⟨h.1, h.2, trivial⟩

/-- A continuation at the script test still has the original
hash arguments, script memory, selection and signing cursor. -/
theorem SelectedThrough.extend {size : hash.length = 20}
    (h : SelectedThrough tx i coin input hash signature key size verdict P)
    (step : ∀ {ptr address array r q v entry t},
      AtSignatureHash (supplied := caller tx i coin) hash signature.data key.data
        ptr address array r q 1 v entry →
      SelectedHash tx i coin hash signature.data 1 entry →
      t.pc = coreRV64SignatureHashBase + 588 →
      InputCursor entry tx.body i i
        (pointBytes (inputBytes tx.body i i hash signature.data size) input) t →
      P entry t → Q entry t) :
    SelectedThrough tx i coin input hash signature key size verdict Q := by
  apply CountThrough.extend h
  rintro ptr address array r q v entry out hashCall origin _ ⟨start, path, first, rows⟩
  refine ⟨start, path, first, rows.extend ?_⟩
  rintro current ⟨atIndex, pair⟩
  refine ⟨atIndex, pair.extend ?_⟩
  rintro t ⟨pc, live, answer⟩
  exact ⟨pc, live, step hashCall origin pc live answer⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter
