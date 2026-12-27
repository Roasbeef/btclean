import BtcLean.Impl.ISA.RV64.Chain.SwitchBlock

/-!
  # A block that btcd has stored

  Before a block gets a node in the block index, btcd has checked it on its own and in the
  context of the headers below it, and it has saved the block. No two stored blocks have the
  same hash. So the hash of the last block determines the whole chain.

  Checked claims:
  * `after_drop`: the headers of a chain without its last blocks.
  * `known_unique`: two chains of stored blocks are the same if their last blocks have the same
    hash.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Consensus
open Go

/-- The block `B` comes behind the state `s`. It has passed all checks that do not need the
coins, and the database has it. -/
structure KnownBlock (C : CoinView) (stored : Hash256 → Option BtcLean.Block) (s : ChainState)
    (B : BtcLean.Block) : Prop where
  /-- The block has passed the checks. -/
  passes : BlockPasses C.pow C.params s B
  /-- It names the block before it. -/
  link : s.headers.head?.map BlockHeader.hash = some B.header.prevBlockHash
  /-- The database has it. -/
  stored : stored B.header.hash = some B
  /-- It is not the genesis block. -/
  start : B.header.hash ≠ C.params.genesis.header.hash

variable {C : CoinView} {stored : Hash256 → Option BtcLean.Block} {bs bs' : List BtcLean.Block}

/-- The headers of a chain without its last blocks. -/
theorem after_drop (C : CoinView) {bs : List BtcLean.Block} {k : Nat} (le : k ≤ bs.length) :
    (C.after bs).headers.drop k = (C.after (bs.drop k)).headers := by
  induction k generalizing bs with
  | zero => rfl
  | succ k ih =>
    obtain ⟨B, bs, rfl⟩ := List.exists_cons_of_length_pos (Nat.zero_lt_of_lt le)
    exact ih (Nat.le_of_succ_le_succ le)

/-- Two chains of stored blocks are the same if their last blocks have the same hash. -/
theorem known_unique
    (one : ∀ (j : Nat) (B : BtcLean.Block), bs[j]? = some B →
      KnownBlock C stored (C.after (bs.drop (j + 1))) B)
    (two : ∀ (j : Nat) (B : BtcLean.Block), bs'[j]? = some B →
      KnownBlock C stored (C.after (bs'.drop (j + 1))) B)
    (same : (C.after bs).headers.head?.map BlockHeader.hash =
      (C.after bs').headers.head?.map BlockHeader.hash) : bs = bs' := by
  induction bs generalizing bs' with
  | nil =>
    cases bs' with
    | nil => rfl
    | cons B bs' => exact absurd (Option.some.inj same).symm (two 0 B rfl).start
  | cons B bs ih =>
    cases bs' with
    | nil => exact absurd (Option.some.inj same) (one 0 B rfl).start
    | cons B' bs' =>
      have hash : B.header.hash = B'.header.hash := Option.some.inj same
      have first := one 0 B rfl
      have second := two 0 B' rfl
      obtain rfl : B = B' := Option.some.inj
        (first.stored.symm.trans ((congrArg stored hash).trans second.stored))
      rw [ih (fun j => one (j + 1)) (fun j => two (j + 1)) (first.link.trans second.link.symm)]

end BtcLean.Impl.ISA.RV64.Chain
