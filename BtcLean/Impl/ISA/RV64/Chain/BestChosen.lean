import BtcLean.Impl.ISA.RV64.Chain.BestExtended
import BtcLean.Impl.ISA.RV64.Chain.BestSwitched
import BtcLean.Impl.ISA.RV64.Chain.Marked

/-!
  # The result of btcd's connectBestChain

  The function has one result for all cases. The best chain is valid, and it is the first choice
  among all chains in the block index.

  Checked claims:
  * `BestExtended.chosen`: the result for a block on top of the best chain.
  * `BestSwitched.chosen`: the result for another chain with more work.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Consensus.Pow
open Go

/-- The function has started at the memory `m` with the registers `u`. The new block is the last
one of the chain `bs`, and its node is in X11. The best chain has the last node `t` and the
blocks of the state `c'` now. -/
structure BestChosen (G : Program) (V : IndexView) (C : CoinView) (S : Given) (m : Memory)
    (old : List (Word × Nat)) (u : Nat → Word) (i v g : Word) (s : BestStore) (c : CoinState)
    (W₀ : Word → Word) (bs : List BtcLean.Block) (T : Nat) (q : Nat → Word) (heap : Memory)
    (s' : BestStore) (t : Word) (W : Word → Word) (c' : CoinState) : Prop where
  /-- The BlockChain in memory. -/
  after : BestAfter G V C S m heap old (u 10) i v s' t (C.after c'.chain).headers W c'
  /-- The best chain is the first choice. The new block is not an exception. -/
  choice : ChainChoice G C S s.status c.stored g W 0#64 t c'.chain
  /-- The nodes are the same. -/
  status : s'.status = s.status
  /-- The database has the same blocks. -/
  stored : c'.stored = c.stored
  /-- The loaded blocks stay. -/
  blocks : ∀ x B n, c.blocks x B n → c'.blocks x B n
  /-- The coin cache fits to the best chain. -/
  settled : c'.ahead = none
  /-- The function has loaded at most this many blocks and coins. -/
  count : c'.count ≤ T
  /-- The function returns no error. -/
  answer : q 11 = 0#64
  /-- The best chain stays the same, or the new block is its last one. -/
  chain : c'.chain = c.chain ∨ c'.chain = bs
  /-- Only nodes of the new chain have a new status. It was `W₀` before. -/
  marked : Marked S (u 11) bs.length W₀ W
  /-- No node is left to save, if none was at the start. -/
  clean : s.dirty = ∅ → s'.dirty = ∅

variable {G : Program} {V : IndexView} {C : CoinView} {S : Given} {m heap : Memory}
  {old : List (Word × Nat)} {u q : Nat → Word} {i v g t : Word} {s : BestStore} {c : CoinState}
  {bs : List BtcLean.Block} {B : BtcLean.Block} {W : Word → Word} {T j : Nat}

/-- The blocks below the last ones are accepted, too. -/
theorem Accepted.drop {k : Nat} (h : Accepted C bs) : Accepted C (bs.drop k) := by
  intro j B at_
  rw [List.getElem?_drop] at at_
  rw [List.drop_drop]
  exact h (k + j) B at_

/-- The blocks above a fork are accepted from the fork up. -/
theorem Accepted.upward {n k : Nat} (h : Accepted C bs) (le : n ≤ bs.length)
    (at_ : (bs.take n).reverse[k]? = some B) :
    C.accepts (C.after (((bs.take n).reverse.take k).reverse ++ bs.drop n)) B := by
  have lt := (List.getElem?_eq_some_iff.mp at_).1
  rw [List.length_reverse, List.length_take_of_le le] at lt
  rw [List.getElem?_reverse (by rwa [List.length_take_of_le le]), List.length_take_of_le le,
    List.getElem?_take_of_lt (by omega)] at at_
  rw [branch_below le lt.le, show n - k = n - 1 - k + 1 by omega]
  exact h _ B at_

/-- The result for a block on top of the best chain. -/
theorem BestExtended.chosen (choice : ChainChoice G C S s.status c.stored g W (u 11) t c.chain)
    (known : KnownAt G C S s.status c.stored g (u 11) (B :: c.chain))
    (complete : ∀ l B, C.accepts (C.after l) B → C.exist (C.after l) B)
    (most : c.count + 4 * B.size ≤ T)
    (h : BestExtended G V C S m old u i v s t (C.after c.chain).headers W c B q heap) :
    ∃ s' t' W' c', BestChosen G V C S m old u i v g s c W (B :: c.chain) T q heap s' t' W' c' := by
  obtain ⟨accept, result⟩ := h
  have yes : C.accepts (C.after c.chain) B := accept.elim (choice.checked _ _ _ known) id
  obtain ⟨p, k, hs, cs, n, -, r₁₀, r₁₁, le, after⟩ | ⟨no, -⟩ := result
  · exact ⟨⟨p, k, s.status, ∅, hs, cs⟩, _, _, { c with
        chain := B :: c.chain
        ahead := none
        view := none
        inputs := none
        count := n }, after, choice.extend known yes, rfl, rfl, fun _ _ _ => id, rfl,
      le.trans most, r₁₁, .inr rfl, withFlag_marked ⟨0, Nat.zero_le _, rfl⟩ (by decide),
      fun _ => rfl⟩
  · exact absurd (complete _ _ yes) no

/-- The result for another chain with more work. -/
theorem BestSwitched.chosen (choice : ChainChoice G C S s.status c.stored g W (u 11) t c.chain)
    (known : KnownAt G C S s.status c.stored g (u 11) bs) (settled : c.ahead = none)
    (fork : ForkAt S (u 11) (C.after bs).headers t (C.after c.chain).headers j) (pos : 0 < j)
    (le : j ≤ bs.length)
    (more : chainWork (C.after c.chain).headers ≤ chainWork (C.after bs).headers)
    (few : c.count ≤ T)
    (h : BestSwitched G V C S m old u i v s t (C.after c.chain).headers W c
      (bs.take (bs.length + 1 - j)).reverse (c.chain.drop (c.chain.length + 1 - j))
      (bs.length + 1 - j) T q heap) :
    ∃ s' t' W' c', BestChosen G V C S m old u i v g s c W bs T q heap s' t' W' c' := by
  have below := known.below choice.tip fork pos
  have whole : (bs.take (bs.length + 1 - j)).reverse.reverse ++
      c.chain.drop (c.chain.length + 1 - j) = bs := by
    rw [List.reverse_reverse, ← below, List.take_append_drop]
  have valid : Accepted C (bs.drop (bs.length + 1 - j)) := below ▸ choice.valid.drop
  have short : bs.length + 1 - j ≤ bs.length := by omega
  obtain ⟨k, low, bad, r₁₀, r₁₁, hs, cs, after⟩ | ⟨-, pass, exist, r₁₀, r₁₁, s', c', status, dirty,
    chain, stored, loaded, fits, count, after⟩ := h
  · exact ⟨{ s with marks := hs, dirty := ∅, coins := cs }, _, _,
      { c with view := none, inputs := none }, after, choice.invalid known (by omega) bad, rfl, rfl,
      fun _ _ _ => id, settled, few, r₁₁, .inl rfl, raise_marked (climb_sub (by omega))
        (by decide), fun _ => rfl⟩
  · rw [whole] at after chain
    rw [← below] at pass
    exact ⟨s', u 11, raise W (climb S (u 11) (bs.length + 1 - j)) 2#64, c',
      by rw [chain]; exact after,
      by rw [chain]; exact choice.switch known short pass valid more, status, stored,
      loaded, fits, count, r₁₁, .inr chain, raise_marked (climb_sub (Nat.sub_le _ _))
        (by decide), fun _ => dirty⟩

end BtcLean.Impl.ISA.RV64.Chain
