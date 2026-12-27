import BtcLean.Impl.ISA.RV64.Chain.Coins.HaveInputs.Round

/-!
# Core's `CCoinsViewCache::HaveInputs` on RV64

This is the test behind `bad-txns-inputs-missingorspent`. The proof takes the contract
of `FetchCoin` as a premise.

Checked claims:

* `haveAll`: the loop returns the answer for all inputs.
* `leads_haveInputs`: the machine code returns true exactly when the Lean function
  `Tx.inputCoins?` finds a coin for every input.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {V : CoinView p H}
  {r u : Nat → Word} {cell b : Word} {tx : Tx} {utxos : UtxoSet} {F F' : List (Word × Nat)}
  {i spent : Nat} {m m₀ mid heap : Memory}

/-- The loop returns the answer for all inputs. -/
theorem haveAll (fetch : FetchesCoins V lib m) (site : HaveSite V r tx utxos F m)
    (plain : ¬tx.Coinbase) (start : readLE m (r 11) 8 = b) {t : State} {k : Nat}
    (rest : i + k = tx.body.inputs.val.length) (lt : i < tx.body.inputs.val.length)
    (now : HaveLoop V lib cell r b tx utxos F m i t) :
    Leads p lib t (HaveBack V r utxos F (tx.body.inputs.val.length * V.cost)
      (tx.inputCoins? utxos).isSome m) := by
  induction k generalizing i t with
  | zero => omega
  | succ k ih =>
    refine (haveRound fetch site plain lt start now).bind ?_
    rintro t (done | ⟨more, now⟩)
    · exact .done done
    · exact ih (by omega) more now

set_option maxRecDepth 65536 in
/-- `HaveInputs` returns true exactly when every input of the transaction has a coin. A
coinbase has no coins, so the function returns true for it. -/
theorem leads_haveInputs (host : Host p lib cell m) (code : Linked p CoreCoinsRV64.image m)
    (fetch : FetchesCoins V lib m) (site : HaveSite V r tx utxos F m) :
    Leads p lib ⟨coreRV64HaveInputsBase, r, m⟩
      (HaveBack V r utxos F (tx.body.inputs.val.length * V.cost) (tx.inputCoins? utxos).isSome
        m) := by
  refine (haveStart (cost := tx.body.inputs.val.length * V.cost) host code site).bind ?_
  rintro ⟨pc, u, heap⟩ (⟨done, none⟩ | ⟨⟨at_, u2, u12, u14, u19, u21, u22, u23, kept, saved, now⟩,
    plain, some⟩)
  · have all : (tx.inputCoins? utxos).isSome = true := by
      by_cases yes : tx.Coinbase
      · rw [Tx.inputCoins?, ite_eq_left yes]
        rfl
      · have zero := none.resolve_left yes
        exact all_held yes fun j lt => absurd lt (by omega)
    rw [all]
    exact .done done
  dsimp only at at_ u2 u12 u14 u19 u21 u22 u23 kept saved now
  subst at_
  obtain ⟨⟨perInput, perInputFixed, inverse⟩, -, -⟩ := (site.inverses.frozen now.same).words
  have code' := saved.code .haveInputs
  rv_run code' 124
  refine haveAll fetch site plain rfl (i := 0) (Nat.zero_add _) some
    ⟨rfl, ?_, by rv_fact, by rv_fact, fun j no => absurd no (Nat.not_lt_zero j), saved, F, ?_⟩
  · constructor
    case kept => dsimp only; rv_keeps
    case u9 => rfl
    all_goals rv_fact
  · rw [Nat.zero_mul]
    exact now

end BtcLean.Impl.ISA.RV64.Chain
