import BtcLean.Impl.ISA.RV64.Chain.CoinExtend
import BtcLean.Impl.ISA.RV64.Chain.Go.BlockBoxAt
import BtcLean.Impl.ISA.RV64.Chain.Go.BlockCoins

/-!
  # The blocks of btcutil in a run with more inputs

  Checked claims:
  * `keep_keep`: a run can add inputs in two steps.
  * `Extends.box`, `Extends.blockBox`: a transaction and a block of btcutil stay in memory.
  * `Extends.blockCoins`: so do the coins of a view and the ids of the transactions.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open BlockRules

variable {G : Program} {S S' : Given} {V : CoinMapView} {m heap : Memory} {b p : Word}
  {hs vs N N' : List (Word × Nat)} {t : CoinTable} {n : Nat} {bs : List Word} {txs : List Tx}
  {tx : Tx} {B : BtcLean.Block}

/-- The ranges of the second step join those of the first one. -/
theorem keep_keep : (S.keep m N).keep heap N' = S.keep heap (N ++ N') := by
  unfold Given.keep
  congr 1
  funext x
  simp only [List.mem_append, or_and_right, exists_or, or_assoc]

/-- A transaction of btcutil stays in memory. -/
theorem Extends.box (e : Extends S S') (h : BoxAt G S b tx) : BoxAt G S' b tx where
  shown := h.shown
  cells := h.cells
  own := e.within h.own
  own' := e.within h.own'
  msg := by
    rw [e.read h.own]
    exact e.tx h.msg
  raw := by
    rw [e.read (h.own'.part (by region)), e.read (h.own'.part (by region))]
    exact h.raw.imp_right fun ⟨cap, raw⟩ => ⟨cap, e.raw (h.own'.part (by region)) raw⟩

/-- A block of btcutil stays in memory. -/
theorem Extends.blockBox (e : Extends S S') (h : BlockBoxAt G S b B) : BlockBoxAt G S' b B where
  shown := h.shown
  own := e.within h.own
  own' := e.within h.own'
  msg := by
    rw [e.data h.own]
    exact e.block h.msg
  count := e.slice (h.own'.part (by region)) h.count
  txs := by
    rw [e.data (h.own'.part (by region))]
    exact e.pointers (fun _ _ => e.box) h.txs
  complete := (e.read (h.own'.part (by region))).trans h.complete

/-- The transactions of a block stay in memory. -/
theorem Extends.ids (e : Extends S S') (h : IdsAt G S m bs vs txs) : IdsAt G S' m bs vs txs :=
  { h with boxes := h.boxes.imp fun _ _ => e.box }

/-- The coins of a view and the ids of the transactions stay in memory. -/
theorem Extends.blockCoins (e : Extends S S') (h : BlockCoins G S V m p bs txs hs t n) :
    BlockCoins G S' V m p bs txs hs t n := by
  obtain ⟨cs, vs, eq, coins, ids, far⟩ := h
  exact ⟨cs, vs, eq, e.coinsIn coins, e.ids ids, far⟩

end BtcLean.Impl.ISA.RV64.Go
