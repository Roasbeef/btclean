import BtcLean.Impl.ISA.RV64.Chain.SigOpCost.HashRound

/-!
# Core's signature operations of script hash inputs on RV64

`GetP2SHSigOpCount` gives the signature operations of the redeem scripts of a
transaction. The proof takes the contract of the coin lookup as a premise.

Checked claims:

* `hashAll`: the loop returns the count of all inputs.
* `leads_getP2SHSigOpCount`: the machine code returns the low half of the count of
  the Lean function `Tx.payToScriptHashSigOpCount`.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Core.Count (sx)
open CoreSpend (Data heapLibrary)
open BtcLean.Script
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {V : CoinView p H}
  {r u : Nat → Word} {cell b : Word} {tx : Tx} {utxos : UtxoSet} {coins : List Coin}
  {F F' : List (Word × Nat)} {i n spent cost : Nat} {m heap : Memory}

/-- The loop returns the count of all inputs. -/
theorem hashAll (cover : lib.Covers (heapLibrary H)) (access : AccessesCoins V lib m)
    (site : CostSite V r (r 2 - 65648#64, 65648) tx utxos coins F m) (plain : ¬tx.Coinbase)
    (start : readLE m (r 10) 8 = b)
    (room : ∃ k, V.room (r 11) m (k + tx.sumOverInputs (hashRoom V) coins)) {t : State} {k : Nat}
    (rest : i + k = tx.body.inputs.val.length) (lt : i < tx.body.inputs.val.length)
    (now : HashLoop V lib cell r b tx utxos coins F m i t) :
    Leads p lib t (HashBack V r utxos F (tx.sumOverInputs (hashRoom V) coins)
      (tx.sumOverInputs hashTerm coins) m) := by
  induction k generalizing i t with
  | zero => omega
  | succ k ih =>
    refine (hashRound cover access site plain lt start room now).bind ?_
    rintro t (done | ⟨more, now⟩)
    · exact .done done
    · exact ih (by omega) more now

set_option maxRecDepth 65536 in
/-- `GetP2SHSigOpCount` counts the signature operations of the script hash inputs. -/
theorem leads_getP2SHSigOpCount (host : Host p lib cell m)
    (code : Linked p CoreConnectRV64.image m) (callees : Linked p CoreBlockRV64.image m)
    (cover : lib.Covers (heapLibrary H)) (access : AccessesCoins V lib m)
    (site : CostSite V r (r 2 - 65648#64, 65648) tx utxos coins F m)
    (room : ∃ k, V.room (r 11) m (k + tx.sumOverInputs (hashRoom V) coins)) :
    Leads p lib ⟨coreRV64GetP2SHSigOpCountBase, r, m⟩
      (HashBack V r utxos F (tx.sumOverInputs (hashRoom V) coins)
        (tx.payToScriptHashSigOpCount coins) m) := by
  refine (hashStart (cost := tx.sumOverInputs (hashRoom V) coins) host code callees site).bind ?_
  rintro ⟨pc, u, heap⟩ (⟨done, none⟩ | ⟨⟨at_, u2, u8, u9, u13, u22, kept, now⟩, plain, some⟩)
  · rw [show tx.payToScriptHashSigOpCount coins = 0 by
      rw [Tx.payToScriptHashSigOpCount]
      rcases none with yes | empty
      · rw [ite_eq_left yes]
      · split
        · rfl
        · rw [← sumFirst_all, empty]
          rfl]
    exact .done done
  dsimp only at at_ u2 u8 u9 u13 u22 kept now
  subst at_
  rw [Tx.payToScriptHashSigOpCount, ite_eq_right plain]
  obtain ⟨⟨perInput, perInputFixed, inverse⟩, -, -⟩ := (site.inverses.frozen now.same).words
  have code' := now.saved.code .getP2SHSigOpCount
  rv_run code' 106
  refine hashAll cover access site plain rfl room (i := 0) (Nat.zero_add _) some
    ⟨rfl, ?_, by rv_fact, by rv_fact, F, now⟩
  constructor
  case u21 => rfl
  case kept => dsimp only; rv_keeps
  all_goals rv_fact

end BtcLean.Impl.ISA.RV64.Chain
