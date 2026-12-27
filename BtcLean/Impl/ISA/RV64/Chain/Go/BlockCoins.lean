import BtcLean.Impl.ISA.RV64.Chain.Go.CoinsAt
import BtcLean.Impl.ISA.RV64.Chain.Go.IdsAt

/-!
  # The coins of a view next to the ids of a block

  A function that connects the transactions of a block changes the map of the view, its
  entries and the cached ids. One list has all these ranges here.

  Checked claims:
  * `BlockCoins.same`: the coins and the ids stay while their memory does.
  * `BlockCoins.box`: one transaction of the block.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic BlockRules

/-- The map at `p` has the entries of the table `t`, and the structures at `bs` have the
transactions `txs` and their ids. All parts that can change lie in the ranges `hs`. -/
def BlockCoins (G : Program) (S : Given) (V : CoinMapView) (m : Memory) (p : Word)
    (bs : List Word) (txs : List Tx) (hs : List (Word × Nat)) (t : CoinTable) (n : Nat) : Prop :=
  ∃ cs vs, hs = cs ++ (boxCells bs ++ vs) ∧ CoinsIn G S V m p cs t n ∧
    IdsAt G S m bs vs txs ∧ ∀ s ∈ cs, Away s (boxCells bs ++ vs)

variable {G : Program} {S : Given} {V : CoinMapView} {m heap : Memory} {p b : Word}
  {bs : List Word} {txs : List Tx} {hs : List (Word × Nat)} {t : CoinTable} {n i : Nat} {tx : Tx}

/-- The coins and the ids stay while their memory does. -/
theorem BlockCoins.same (lib : CoinMapLibrary G V) (h : BlockCoins G S V m p bs txs hs t n)
    (same : ∀ s ∈ hs, Same s m heap) : BlockCoins G S V heap p bs txs hs t n := by
  obtain ⟨cs, vs, rfl, coins, ids, far⟩ := h
  exact ⟨cs, vs, rfl, coins.same lib fun s mem => same s (List.mem_append_left _ mem),
    ids.same fun s mem => same s (List.mem_append_right _ mem), far⟩

/-- The number of keys is a bound. -/
theorem BlockCoins.grow {n' : Nat} (lib : CoinMapLibrary G V)
    (h : BlockCoins G S V m p bs txs hs t n) (le : n ≤ n') :
    BlockCoins G S V m p bs txs hs t n' := by
  obtain ⟨cs, vs, eq, coins, ids, far⟩ := h
  exact ⟨cs, vs, eq, coins.grow lib le, ids, far⟩

/-- One transaction of the block. -/
theorem BlockCoins.box (h : BlockCoins G S V m p bs txs hs t n) (one : bs[i]? = some b)
    (two : txs[i]? = some tx) : BoxAt G S b tx := by
  obtain ⟨_, _, _, _, ids, _⟩ := h
  exact ids.box one two

end BtcLean.Impl.ISA.RV64.Go
