import BtcLean.Impl.ISA.RV64.Chain.Coins.AddCoins.Rule
import BtcLean.Impl.ISA.RV64.Chain.Connect.EarlyHeld

/-!
# The search for old outputs in `ConnectBlock`

If BIP30 is enforced, the function asks the set of coins for every output of every transaction of
the block.

Checked claims:

* `SearchRegs.after`: the registers of the search survive code that keeps them.
* `createsNone_iff`: the block meets the rule exactly if the set has none of these outputs.
* `outputTotal_drop`: the number of outputs of the last transactions.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Consensus (CreatesNoUnspent)
open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Symbolic
open Wide

variable {r u w : Nat → Word} {last : Word} {tx : Tx} {txs : List Tx} {coins : UtxoSet} {i : Nat}

/-- The registers of the search. The list of transactions ends at `last`. -/
structure SearchRegs (r : Nat → Word) (last : Word) (u : Nat → Word) : Prop where
  /-- The registers of the code before the loop. -/
  early : EarlyRegs r u
  /-- The outpoint. -/
  u18 : u 18 = r 2 - 1208#64
  /-- The inverse for the size of an output. -/
  u19 : u 19 = 14757395258967641293#64
  /-- The end of the list. -/
  u27 : u 27 = last

/-- They survive code that keeps them. -/
theorem SearchRegs.after (h : SearchRegs r last u)
    (kept : Keeps [2, 3, 4, 9, 18, 19, 24, 26, 27] w u) : SearchRegs r last w :=
  ⟨h.early.after fun k mem => kept k (by revert k; decide), (kept 18 (by decide)).trans h.u18,
    (kept 19 (by decide)).trans h.u19, (kept 27 (by decide)).trans h.u27⟩

/-- The set has the output `j` of the transaction `i`. -/
def OldOutput (coins : UtxoSet) (txs : List Tx) (i j : Nat) : Prop :=
  ∃ lt : i < txs.length, j < txs[i].body.outputs.val.length ∧ madePoint txs[i] j ∈ coins

/-- The rule asks for these outpoints. -/
theorem createsNone_iff : CreatesNoUnspent coins txs ↔ ∀ i j, ¬OldOutput coins txs i j := by
  have point (tx : Tx) (o : OutPoint) : o ∈ tx.body.creates.map Prod.fst ↔
      ∃ j < tx.body.outputs.val.length, madePoint tx j = o := by
    rw [List.mem_iff_getElem]
    simp [TxBody.creates, madePoint, Tx.txid]
  constructor
  · rintro none i j ⟨lt, lt', old⟩
    exact none _ (List.getElem_mem lt) _ ((point _ _).2 ⟨j, lt', rfl⟩) old
  · intro none tx mem o made old
    obtain ⟨i, lt, rfl⟩ := List.mem_iff_getElem.mp mem
    obtain ⟨j, lt', rfl⟩ := (point _ _).1 made
    exact none i j ⟨lt, lt', old⟩

/-- The number of outputs. -/
def outputTotal (txs : List Tx) : Nat := (txs.map fun tx => tx.body.outputs.val.length).sum

/-- The outputs of a transaction and of the later ones. -/
theorem outputTotal_drop (lt : i < txs.length) : outputTotal (txs.drop i) =
    txs[i].body.outputs.val.length + outputTotal (txs.drop (i + 1)) := by
  rw [List.drop_eq_getElem_cons lt]
  rfl

end BtcLean.Impl.ISA.RV64.Chain
