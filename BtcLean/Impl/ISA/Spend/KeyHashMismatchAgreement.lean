import BtcLean.Impl.ISA.Spend.KeyHashConstructorReject
import BtcLean.Impl.ISA.Spend.KeyHashReject

/-!
  # Flagged btcd agreement on every two-push P2PKH hash mismatch

  The independent Script result is false regardless of the witness.
  With witness checking enabled, a nonempty selected witness leads
  to an earlier constructor error. Otherwise both real constructors
  return engines and EQUALVERIFY reports the mismatch.

  Checked claims:
  * On the Execute path every choice of digest and error service
    scratch yields the same verdict as scriptCheck on both targets.
  * The selected witness alone decides which public method rejects.
-/

namespace BtcLean.Impl.ISA.Spend.FlaggedConstructors

open BtcLean.Script
open BtcLean.Impl.Btcd.RiscV (readLE)
open Tokenizer (word)

set_option maxRecDepth 65536

variable {tx : Tx} {block : BtcLean.Block} {coins : List Coin} {i : Nat}
  {input : TxIn} {coin : Coin} {hash : List UInt8} {signature key : Token}
  {flags : Flags}

/-- Both NewEngine calls succeed. The same engines subsequently
return error 21 from Execute, agreeing with the selected Script
result for any independent scratch contents in the ten services. -/
def MismatchAgreement (flags : Flags) (coins : List Coin) (i : Nat) (tx : Tx)
    (input : TxIn) (coin : Coin) (hash : List UInt8) (signature key : Token) : Prop :=
  let sig := input.scriptSig.code.val
  let ok := scriptCheck flags coins i tx
  ok = false ∧
  ∃ mr mx rv x r g,
    Returned mr mx flags tx.body i input sig coin.output.scriptPubKey.code.val rv x ∧
    Observed mr mx flags tx.body i rv x ∧
    (flags.witness = true →
      readLE mr 0x4048 8 = word (tx.inputWitness i).length ∧
      readLE mx 0x4048 8 = word (tx.inputWitness i).length) ∧
    ShaReached mr mx flags tx.body i sig hash signature key rv x r g ∧
    ∀ r₁ r₂ r₃ x₁ x₂ x₃, ∃ z w,
      DigestReached mr mx flags tx.body i sig hash signature key rv x r g r₁ r₂ r₃ x₁ x₂ x₃ z w ∧
      ∀ rl rr xl xr, ∃ rf xf,
        Rejected mr mx flags tx.body i sig hash signature key rv x z w rl rr xl xr rf xf ok

/-- For a selected key with the wrong hash and no unexpected witness,
the two real Execute errors agree with the independent Script verdict. -/
theorem mismatch_of_weight (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (different : Hash160.hash160 key.data ≠ hash)
    (combo : flags.witness = true → flags.p2sh = true)
    (allowed : flags.witness = true → tx.inputWitness i = []) :
    MismatchAgreement flags coins i tx input coin hash signature key := by
  have no := scriptCheck_keyHashFlags_reject flags ordered selected spent seq pk size
    (scriptCheck_keyHashReject ordered selected spent rfl pk seq size different)
  obtain ⟨_, mr, mx, rv, x, r, g, run, observed, seen, calls⟩ :=
    sha_of_weight weight member ordered selected spent seq pk size combo allowed
  refine ⟨no, mr, mx, rv, x, r, g, run, observed, seen, calls, ?_⟩
  rw [pk] at run
  intro r₁ r₂ r₃ x₁ x₂ x₃
  obtain ⟨z, w, digests⟩ := calls.digest run seq r₁ r₂ r₃ x₁ x₂ x₃
  refine ⟨z, w, digests, ?_⟩
  rw [no]
  exact digests.reject run seq size different

/-- For every selected witness and admissible flag word on a key hash
mismatch, both linked targets agree with the false Script verdict.
The selected witness decides between NewEngine and Execute errors. -/
theorem reject_of_weight (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (seq : PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (different : Hash160.hash160 key.data ≠ hash)
    (combo : flags.witness = true → flags.p2sh = true) :
    scriptCheck flags coins i tx = false ∧
      if flags.witness = true ∧ tx.inputWitness i ≠ [] then
        UnexpectedWitness.Agreement flags coins i tx input coin
      else MismatchAgreement flags coins i tx input coin hash signature key := by
  by_cases unexpected : flags.witness = true ∧ tx.inputWitness i ≠ []
  · have early := classify_of_weight weight member ordered selected spent seq pk size combo
    rw [ite_eq_left unexpected] at early ⊢
    exact ⟨early.1, early⟩
  have empty : flags.witness = true → tx.inputWitness i = [] := by
    intro on
    by_contra ne
    exact unexpected ⟨on, ne⟩
  have late := mismatch_of_weight weight member ordered selected spent seq pk size different
    combo empty
  rw [ite_eq_right unexpected]
  exact ⟨late.1, late⟩

end BtcLean.Impl.ISA.Spend.FlaggedConstructors
