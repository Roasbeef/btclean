import BtcLean.Impl.ISA.Spend.KeyHashEmptyConstructors
import BtcLean.Impl.ISA.Spend.KeyHashEmptyRejected

/-!
  # Both btcd paths for an OP_0 signature and a nonempty key

  The selected witness determines whether the constructors return an
  error. Otherwise, their real engine pointers start the same two
  checked hash computations. All ten service scratch inputs stay free.

  Checked claims:
  * The selected Script verdict is false for every admissible flag record.
  * Each measured public error agrees with this verdict.
-/

namespace BtcLean.Impl.ISA.Spend.FlaggedConstructors

open BtcLean.Script
open BtcLean.Impl.Btcd.RiscV (Memory readLE)
open SpendImages Tokenizer

set_option maxRecDepth 65536

variable {tx : Tx} {block : BtcLean.Block} {coins : List Coin} {i : Nat}
  {input : TxIn} {coin : Coin} {hash : List UInt8} {key : Token}
  {flags : Flags}

/-- The selected witness chooses between the constructor errors and
the two Execute paths. Every scratch choice yields the Script verdict. -/
def GoEmptySignature (flags : Flags) (coins : List Coin) (i : Nat) (tx : Tx)
    (input : TxIn) (coin : Coin) (hash : List UInt8) (key : Token) : Prop :=
  let sig := input.scriptSig.code.val
  let ok := scriptCheck flags coins i tx
  ok = false ∧
  if flags.witness = true ∧ tx.inputWitness i ≠ [] then
    UnexpectedWitness.Agreement flags coins i tx input coin
  else
    ∃ mr mx rv x r g,
      Returned mr mx flags tx.body i input sig coin.output.scriptPubKey.code.val rv x ∧
      Observed mr mx flags tx.body i rv x ∧
      (flags.witness = true →
        readLE mr 0x4048 8 = word (tx.inputWitness i).length ∧
        readLE mx 0x4048 8 = word (tx.inputWitness i).length) ∧
      ShaReached mr mx flags tx.body i sig hash ⟨0, []⟩ key rv x r g ∧
      ∀ r₁ r₂ r₃ x₁ x₂ x₃, ∃ z w,
        DigestReached mr mx flags tx.body i sig hash ⟨0, []⟩ key rv x r g
          r₁ r₂ r₃ x₁ x₂ x₃ z w ∧
        ∀ rl rr xl xr, ∃ out last,
          EmptyRejected mr mx flags tx.body i sig hash key rv x z w rl rr xl xr out last ok

/-- The selected OP_0 signature is rejected by Script and the two
public btcd callers for every permitted choice of service scratch. -/
theorem go_emptySignature_of_weight (weight : block.WeightWithinLimit) (member : tx ∈ block.txs.val)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (push : EmptySignaturePush input.scriptSig.code.val key)
    (pk : coin.output.scriptPubKey.code.val = payToPubKeyHashScript hash)
    (size : hash.length = 20) (combo : flags.witness = true → flags.p2sh = true) :
    GoEmptySignature flags coins i tx input coin hash key := by
  obtain ⟨no, paths⟩ := empty_construct_of_weight weight member ordered selected spent push pk
    size combo
  refine ⟨no, ?_⟩
  split at paths
  · rename_i early
    rw [ite_eq_left early]
    exact paths
  rename_i ordinary
  rw [ite_eq_right ordinary]
  obtain ⟨mr, mx, rv, x, run, seen, witness⟩ := paths
  have seq : InitialPushSequence input.scriptSig.code.val [⟨0, []⟩, key] :=
    .inr ⟨key, rfl, push⟩
  have first := run
  rw [pk] at run
  obtain ⟨r, g, sha⟩ := run.shaInitial seq size
  refine ⟨mr, mx, rv, x, r, g, first, seen, witness, sha, ?_⟩
  intro r₁ r₂ r₃ x₁ x₂ x₃
  obtain ⟨z, w, calls⟩ := sha.digestInitial run seq r₁ r₂ r₃ x₁ x₂ x₃
  refine ⟨z, w, calls, ?_⟩
  rw [no]
  exact calls.emptyReject run push size

end BtcLean.Impl.ISA.Spend.FlaggedConstructors
