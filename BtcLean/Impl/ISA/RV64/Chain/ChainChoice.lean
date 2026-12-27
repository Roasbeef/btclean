import BtcLean.Impl.ISA.RV64.Chain.KnownAt

/-!
  # What btcd knows about the chains in its block index

  Each node has a status. One bit says that all checks of the block have succeeded. Two other
  bits say that a check of the block, or of a block below it, has failed. The best chain is
  valid. Each chain with more work has a node with a failed check.

  Checked claims:
  * `ChainChoice.clean`: no node of the best chain has a failed check.
  * `ChainChoice.best`: no valid chain in the index has more work than the best one.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Consensus.Pow
open Go

/-- The function checkConnectBlock accepts each block of the chain. -/
def Accepted (C : CoinView) (bs : List BtcLean.Block) : Prop :=
  ∀ (j : Nat) (B : BtcLean.Block), bs[j]? = some B → C.accepts (C.after (bs.drop (j + 1))) B

/-- It refuses a block of the chain. -/
def Refuted (C : CoinView) (bs : List BtcLean.Block) : Prop :=
  ∃ (j : Nat) (B : BtcLean.Block), bs[j]? = some B ∧ ¬C.accepts (C.after (bs.drop (j + 1))) B

/-- The best chain has the blocks `cs` and the last node `t`. The nodes have the status `W`. The
node `y` can be an exception, because btcd has not compared its chain with the best one yet.
There is no exception if `y` is nil. -/
structure ChainChoice (G : Program) (C : CoinView) (S : Given) (ks : List (Word × Nat))
    (stored : Hash256 → Option BtcLean.Block) (g : Word) (W : Word → Word) (y t : Word)
    (cs : List BtcLean.Block) : Prop where
  /-- The best chain is in the index. -/
  tip : KnownAt G C S ks stored g t cs
  /-- The database has the genesis block. -/
  root : stored C.params.genesis.header.hash = some C.params.genesis
  /-- The function checkConnectBlock accepts each block of the best chain. -/
  valid : Accepted C cs
  /-- It accepts each block with the bit for valid blocks. -/
  checked : ∀ (x : Word) (B : BtcLean.Block) (bs : List BtcLean.Block),
    KnownAt G C S ks stored g x (B :: bs) → W x &&& 2#64 ≠ 0#64 → C.accepts (C.after bs) B
  /-- If a node has a failed check, then the function refuses a block of its chain. -/
  failed : ∀ (x : Word) (bs : List BtcLean.Block), KnownAt G C S ks stored g x bs →
    W x &&& 12#64 ≠ 0#64 → Refuted C bs
  /-- A chain with more work has a node with a failed check. -/
  most : ∀ (x : Word) (bs : List BtcLean.Block), KnownAt G C S ks stored g x bs → x ≠ y →
    chainWork (C.after cs).headers < chainWork (C.after bs).headers →
      ∃ j ≤ bs.length, W (back S x j) &&& 12#64 ≠ 0#64

variable {G : Program} {C : CoinView} {S : Given} {ks : List (Word × Nat)}
  {stored : Hash256 → Option BtcLean.Block} {g y t x : Word} {W : Word → Word}
  {bs cs : List BtcLean.Block} {k : Nat}

/-- A block below the last ones is a block of the chain. -/
theorem Refuted.lower (h : Refuted C (bs.drop k)) : Refuted C bs := by
  obtain ⟨j, B, at_, refuse⟩ := h
  rw [List.getElem?_drop] at at_
  rw [List.drop_drop] at refuse
  exact ⟨k + j, B, at_, refuse⟩

/-- A chain with a refused block is not accepted. -/
theorem Refuted.not_accepted (h : Refuted C bs) : ¬Accepted C bs := fun all => by
  obtain ⟨j, B, at_, refuse⟩ := h
  exact refuse (all j B at_)

/-- No node of the best chain has a failed check. -/
theorem ChainChoice.clean (h : ChainChoice G C S ks stored g W y t cs) (le : k ≤ cs.length) :
    W (back S t k) &&& 12#64 = 0#64 := by
  by_contra bad
  exact (h.failed _ _ (h.tip.drop le) bad).lower.not_accepted h.valid

/-- No node of a valid chain has a failed check. -/
theorem ChainChoice.good (h : ChainChoice G C S ks stored g W y t cs)
    (known : KnownAt G C S ks stored g x bs)
    (valid : Accepted C bs) (le : k ≤ bs.length) : W (back S x k) &&& 12#64 = 0#64 := by
  by_contra bad
  exact (h.failed _ _ (known.drop le) bad).lower.not_accepted valid

/-- No valid chain in the index has more work than the best one. -/
theorem ChainChoice.best (h : ChainChoice G C S ks stored g W y t cs)
    (known : KnownAt G C S ks stored g x bs) (other : x ≠ y)
    (valid : Accepted C bs) :
    chainWork (C.after bs).headers ≤ chainWork (C.after cs).headers := by
  by_contra! more
  obtain ⟨j, le, bad⟩ := h.most x bs known other more
  exact bad (h.good known valid le)

end BtcLean.Impl.ISA.RV64.Chain
