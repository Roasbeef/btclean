import BtcLean.Impl.ISA.X86.Chain.Coins.HaveInputs.Round

/-!
# Core's `CCoinsViewCache::HaveInputs` on x86-64

This is the test behind `bad-txns-inputs-missingorspent`. The proof takes the contract
of `FetchCoin` as a premise.

Checked claims:

* `haveAll`: the loop returns the answer for all inputs.
* `leads_haveInputs`: the machine code returns true exactly when the Lean function
  `Tx.inputCoins?` finds a coin for every input.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (all_held)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {V : CoinView p H}
  {fs b : Word} {r : Nat → Word} {f : Flags} {tx : Tx} {utxos : UtxoSet}
  {F : List (Word × Nat)} {i : Nat} {m : Memory}

/-- The loop returns the answer for all inputs. -/
theorem haveAll (host : Host p lib fs) (fetch : FetchesCoins V lib fs m)
    (site : HaveSite V r tx utxos F m) (plain : ¬tx.Coinbase) (start : readLE m (r 6) 8 = b)
    {t : State} {k : Nat} (rest : i + k = tx.body.inputs.val.length)
    (lt : i < tx.body.inputs.val.length) (now : HaveLoop V fs r b tx utxos F m i t) :
    Leads p lib t (HaveBack V r f fs utxos F (tx.body.inputs.val.length * V.cost)
      (tx.inputCoins? utxos).isSome m) := by
  induction k generalizing i t with
  | zero => omega
  | succ k ih =>
    refine (haveRound (f := f) host fetch site plain lt start now).bind ?_
    rintro t (done | ⟨more, now⟩)
    · exact .done done
    · exact ih (by omega) more now

set_option maxRecDepth 65536 in
/-- `HaveInputs` returns true exactly when every input of the transaction has a coin. A
coinbase has no coins, so the function returns true for it. -/
theorem leads_haveInputs (host : Host p lib fs) (code : Linked p CoreCoinsAMD64.image m)
    (fetch : FetchesCoins V lib fs m) (site : HaveSite V r tx utxos F m) :
    Leads p lib ⟨coreAMD64HaveInputsBase, r, f, m, fs⟩
      (HaveBack V r f fs utxos F (tx.body.inputs.val.length * V.cost)
        (tx.inputCoins? utxos).isSome m) := by
  refine (haveStart (cost := tx.body.inputs.val.length * V.cost) host code site).bind ?_
  rintro ⟨_, u, g, heap, seg⟩ (⟨done, none⟩ |
    ⟨⟨at_, tls, u4, df, u15, u1, u2, u12, u13, u14, saved, now⟩, plain, some⟩)
  · have all : (tx.inputCoins? utxos).isSome = true := by
      by_cases yes : tx.Coinbase
      · rw [Tx.inputCoins?, ite_eq_left yes]
        rfl
      · have zero := none.resolve_left yes
        exact all_held yes fun j lt => absurd lt (by omega)
    rw [all]
    exact .done done
  dsimp only at at_ tls u4 df u15 u1 u2 u12 u13 u14 saved now
  subst at_
  obtain rfl := tls.symm
  replace now := fun _ : Unit => now
  have code' := saved.code .haveInputs
  x_run code' 139
  refine haveAll host fetch site plain rfl (i := 0) (Nat.zero_add _) some
    ⟨rfl, rfl, ?_, by x_fact, by x_fact, fun j no => absurd no (Nat.not_lt_zero j), saved, F, ?_⟩
  · constructor
    case u3 => rfl
    case u5 => rfl
    all_goals x_fact
  · rw [Nat.zero_mul]
    exact now ()

end BtcLean.Impl.ISA.X86.Chain
