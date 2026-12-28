import BtcLean.Impl.ISA.RV64.Chain.BtcdRootLoop

/-!
  # The last transaction in btcd's merkle root on RV64

  If the number of transactions is odd, the last one counts twice. The method
  calcMerkleRoot asks for its id again and adds it to the store.

  Checked claims:
  * `leads_rootLast`: behind this part the store has one leaf or an even number of them.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {c : RootCall} {d : Word} {cap e : Nat}
  {more : List (Word × Nat)} {m : Memory} {r : Nat → Word} {h : Hash256} {post : State → Prop}

/-- The cost of one transaction is a part of the cost of all. -/
theorem idsCost_mem {txs : List Tx} {tx : Tx} (mem : tx ∈ txs) :
    idCost G tx + 2 * G.fee ≤ idsCost G txs :=
  List.single_le_sum (by simp) _ (List.mem_map.mpr ⟨tx, mem, rfl⟩)

set_option maxRecDepth 65536 in
/-- The part behind the loop over the transactions. -/
theorem leads_rootLast (fix : RootRoom G S c) (pos : 0 < c.txs.length)
    (level : Level c.txs.length (forest (leaves c.witness c.txs)) h)
    (st : RootState G S c d cap c.txs.length (forest (leaves c.witness c.txs)) more
      (idsCost G c.txs + e) m) (regs : RootRegisters G c r)
    (one : ∀ q, RootState G S c d cap c.txs.length [h] more (idsCost G c.txs + e) m → q 2 = c.sp →
      q 27 = G.thread → q 10 = c.s → Leads G.p G.lib ⟨0x2ee95c#64, q, m⟩ post)
    (many : ∀ d' cap' n roots more' q heap, n % 2 = 0 → n ≤ 2 ^ 62 → Level n roots h →
      RootState G S c d' cap' n roots more' e heap → q 2 = c.sp → q 27 = G.thread → q 10 = c.s →
      Leads G.p G.lib ⟨0x2eea7c#64, q, heap⟩ post) :
    Leads G.p G.lib ⟨0x2ee7c4#64, r, m⟩ post := by
  have frame := fix.frame
  have args := fix.args
  have own := fix.store
  have few := fix.few
  have ⟨top, thread, store, list, len, flag⟩ := regs
  have ⟨jumps, code, sizes, now, boxes, array, away, small, at_, fit, link', self', list', len',
    flag'⟩ := st
  have number := at_.leaves
  have still := now.world.still
  obtain ⟨n, count⟩ : ∃ n, c.txs.length = n + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
  rw [count] at len number
  go_run
  rw [length_pred]
  by_cases single : n = 0
  · subst single
    rw [ite_eq_left rfl]
    refine one _ ?_ (by tx_fact) (by tx_fact) (by tx_fact)
    have one : Level 1 (forest (leaves c.witness c.txs)) h := by rwa [count] at level
    rwa [one.one] at st
  have low {k : Nat} (lt : k < 2 ^ 63) (big : k ≠ 0) : ¬BitVec.ofNat 64 k = 0#64 := fun zero => by
    have := congrArg BitVec.toNat zero
    simp only [BitVec.toNat_ofNat] at this
    omega
  rw [ite_eq_right (low (by omega) single)]
  go_run
  rw [ite_eq_right (low (by omega) (by omega))]
  go_run
  have parity : BitVec.ofNat 64 (n + 1) &&& 1#64 = 0#64 ↔ (n + 1) % 2 = 0 := by
    have value : (BitVec.ofNat 64 (n + 1) &&& 1#64).toNat = (n + 1) % 2 := by
      rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      exact Nat.and_one_is_mod _
    exact ⟨fun zero => by rw [← value, zero]; rfl, fun zero => BitVec.eq_of_toNat_eq (by
      rw [value, zero]; rfl)⟩
  by_cases even : (n + 1) % 2 = 0
  · rw [ite_eq_left (parity.mpr even)]
    exact many d cap _ _ more _ m (by omega) (by omega) level (st.cheaper (Nat.le_add_left _ _))
      (by tx_fact) (by tx_fact) (by tx_fact)
  rw [ite_eq_right (parity.not.mpr even)]
  have lt : n < c.txs.length := by omega
  have last : c.txs[n]? = some c.txs[n] := List.getElem?_eq_getElem lt
  have shown := (fix.items.at_ lt).1
  have within := (fix.items.at_ lt).2.1
  have leaf_at := leaves_at (witness := c.witness) last
  obtain ⟨rest, more_roots, roots⟩ := forest_last (xs := leaves c.witness c.txs)
    (by rw [leaves_length, count]; exact leaf_at) (by rw [leaves_length]; omega)
    (by rw [leaves_length]; omega)
  have pays := idsCost_mem (G := G) (List.mem_of_getElem? last)
  replace st := st.cheaper (e' := e + 2 * G.fee + idCost G c.txs[n]) (by omega)
  rw [roots] at st level
  have filled := level.filled
  replace level := level.again (by omega) more_roots
  have tail (y : Hash256) (d' : Word) (cap' : Nat) (more' : List (Word × Nat)) (q : Nat → Word)
      (heap : Memory) (eq : leaf c.witness n c.txs[n] = y) (top : q 2 = c.sp)
      (thread : q 27 = G.thread)
      (st : RootState G S c d' cap' (c.txs.length + 1) (carry c.txs.length
        (leaf c.witness n c.txs[n] :: rest) y) more' e heap) :
      Leads G.p G.lib ⟨0x2ee956#64, q, heap⟩ post := by
    have code := st.code
    have self := st.self
    rw [← eq] at st
    go_run 1268
    exact many d' cap' _ _ more' _ heap (by omega) (by omega) level st (by tx_fact) (by tx_fact)
      (by tx_fact)
  clear now boxes at_ link' self' list' len' flag'
  go_run
  cases w : c.witness
  · rw [ite_eq_left (by decide)]
    go_run 798
    rw [length_pred, item_shift]
    go_run
    refine leads_rootAsk (h := c.txs[n].txid) fix st (by tx_fact) (by tx_fact)
      (by simp only [↓readPut]; decide) last (by tx_fact) (.inl ⟨rfl, rfl⟩) ?_
    intro new q heap top thread st shown held away value _
    simp only [↓readPut]
    refine leads_rootPut4 fix st top thread shown away value filled (by omega) ?_
    intro d' cap' q heap top thread st _
    exact tail _ _ _ _ _ _ (leaf_txid w) top thread st
  · rw [ite_eq_right (by decide)]
    go_run 610
    rw [length_pred, item_shift]
    go_run
    refine leads_rootAsk (h := c.txs[n].wtxid) fix st (by tx_fact) (by tx_fact)
      (by simp only [↓readPut]; decide) last (by tx_fact) (.inr ⟨rfl, rfl⟩) ?_
    intro new q heap top thread st shown held away value _
    simp only [↓readPut]
    refine leads_rootPut3 fix st top thread shown away value filled (by omega) ?_
    intro d' cap' q heap top thread st _
    have code := st.code
    go_run 974
    exact tail _ _ _ _ _ _ (leaf_wtxid w single) top thread st

end BtcLean.Impl.ISA.RV64.Chain
