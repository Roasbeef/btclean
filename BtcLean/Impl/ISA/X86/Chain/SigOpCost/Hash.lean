import BtcLean.Impl.ISA.X86.Chain.SigOpCost.HashRound

/-!
# Core's signature operations of script hash inputs on x86-64

`GetP2SHSigOpCount` gives the signature operations of the redeem scripts of a
transaction. The proof takes the contract of the coin lookup as a premise.

Checked claims:

* `hashAll`: the loop returns the count of all inputs.
* `leads_getP2SHSigOpCount`: the machine code returns the low half of the count of
  the Lean function `Tx.payToScriptHashSigOpCount`.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (hashRoom hashTerm sumFirst_all)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Script
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {V : CoinView p H}
  {fs b : Word} {r : Nat → Word} {f : Flags} {tx : Tx} {utxos : UtxoSet} {coins : List Coin}
  {F : List (Word × Nat)} {i : Nat} {m : Memory}

/-- The loop returns the count of all inputs. -/
theorem hashAll (host : Host p lib fs) (cover : lib.Covers (heapLibrary (native H)))
    (access : AccessesCoins V lib fs m) (site : CostSite V r 65640 tx utxos coins F m)
    (plain : ¬tx.Coinbase) (start : readLE m (r 7) 8 = b)
    (room : ∃ k, V.room (r 6) m (k + tx.sumOverInputs (hashRoom V) coins)) {t : State} {k : Nat}
    (rest : i + k = tx.body.inputs.val.length) (lt : i < tx.body.inputs.val.length)
    (now : HashLoop V fs r b tx utxos coins F m i t) :
    Leads p lib t (HashBack V r f fs utxos F (tx.sumOverInputs (hashRoom V) coins)
      (tx.sumOverInputs hashTerm coins) m) := by
  induction k generalizing i t with
  | zero => omega
  | succ k ih =>
    refine (hashRound (f := f) host cover access site plain lt start room now).bind ?_
    rintro t (done | ⟨more, now⟩)
    · exact .done done
    · exact ih (by omega) more now

set_option maxRecDepth 65536 in
/-- `GetP2SHSigOpCount` counts the signature operations of the script hash inputs. -/
theorem leads_getP2SHSigOpCount (host : Host p lib fs) (code : Linked p CoreConnectAMD64.image m)
    (callees : Linked p CoreBlockAMD64.image m) (cover : lib.Covers (heapLibrary (native H)))
    (access : AccessesCoins V lib fs m) (site : CostSite V r 65640 tx utxos coins F m)
    (room : ∃ k, V.room (r 6) m (k + tx.sumOverInputs (hashRoom V) coins)) :
    Leads p lib ⟨coreAMD64GetP2SHSigOpCountBase, r, f, m, fs⟩
      (HashBack V r f fs utxos F (tx.sumOverInputs (hashRoom V) coins)
        (tx.payToScriptHashSigOpCount coins) m) := by
  refine (hashStart (cost := tx.sumOverInputs (hashRoom V) coins) host code callees site).bind ?_
  rintro ⟨_, u, g, heap, seg⟩ (⟨done, none⟩ | ⟨⟨at_, tls, u4, u13, u14, u2, df, now⟩, plain, some⟩)
  · rw [show tx.payToScriptHashSigOpCount coins = 0 by
      rw [Tx.payToScriptHashSigOpCount]
      rcases none with yes | empty
      · rw [ite_eq_left yes]
      · split
        · rfl
        · rw [← sumFirst_all, empty]
          rfl]
    exact .done done
  dsimp only at at_ tls u4 u13 u14 u2 df now
  subst at_
  obtain rfl := tls.symm
  rw [Tx.payToScriptHashSigOpCount, ite_eq_right plain]
  have stack := site.stack
  have code' := now.saved.code .getP2SHSigOpCount
  x_run code' 132
  refine leads_pause (known := fun mid => Changes [(r 4 - 76#64, 4)] heap mid ∧
    readLE mid (r 4 - 76#64) 4 = 0#64) ⟨by region, by x_fact; rfl⟩ ?_
  rintro mid ⟨stores, zero⟩
  refine hashAll host cover access site plain rfl room (i := 0) (Nat.zero_add _) some
    ⟨rfl, rfl, ?_, by x_fact, by x_fact, zero, F, now.below host stack stores (by region)
      (by region)⟩
  constructor <;> x_fact

end BtcLean.Impl.ISA.X86.Chain
