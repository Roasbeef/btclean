import BtcLean.Impl.ISA.X86.Chain.BtcdRootLoop

/-!
  # The last transaction in btcd's merkle root on x86-64

  If the number of transactions is odd, the last one counts twice. The method
  calcMerkleRoot asks for its id again and adds it to the store.

  Checked claims:
  * `leads_rootLast`: behind this part the store has one leaf or an even number of them.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Given)
open BtcLean.Impl.ISA.RV64.Chain (length_pred)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {c : RootCall} {d : Word} {cap e : Nat}
  {more : List (Word × Nat)} {m : Memory} {r : Nat → Word} {h : Hash256} {f : Flags} {fs : Word}
  {post : State → Prop}

/-- The cost of one transaction is a part of the cost of all. -/
theorem idsCost_mem {txs : List Tx} {tx : Tx} (mem : tx ∈ txs) :
    idCost G tx + 2 * G.fee ≤ idsCost G txs :=
  List.single_le_sum (by simp) _ (List.mem_map.mpr ⟨tx, mem, rfl⟩)

/-- The code computes the address of the last pointer in the array. -/
theorem last_shift (a : Word) (n : Nat) :
    a + (BitVec.ofNat 64 (n + 1) <<< 3 + 18446744073709551608#64) =
      a + BitVec.ofNat 64 (8 * n) := by
  rw [← BitVec.add_assoc, item_shift, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc,
    BitVec.add_assoc, show 8#64 + 18446744073709551608#64 = 0#64 from rfl, BitVec.add_zero]

set_option maxRecDepth 65536 in
/-- The part behind the loop over the transactions. -/
theorem leads_rootLast (fix : RootRoom G S c) (pos : 0 < c.txs.length)
    (level : Level c.txs.length (forest (leaves c.witness c.txs)) h)
    (st : RootState G S c d cap c.txs.length (forest (leaves c.witness c.txs)) more
      (idsCost G c.txs + e) m) (mid : Midway G 88 c.u c.start r m) (regs : RootRegisters c r)
    (one : ∀ q g, RootState G S c d cap c.txs.length [h] more (idsCost G c.txs + e) m →
      Midway G 88 c.u c.start q m → q 0 = c.s → q 2 = c.u 4 + 8#64 →
      Leads G.p G.lib ⟨0x7bbbd4#64, q, g, m, fs⟩ post)
    (many : ∀ d' cap' n roots more' q g heap, n % 2 = 0 → n ≤ 2 ^ 62 → Level n roots h →
      RootState G S c d' cap' n roots more' e heap → Midway G 88 c.u c.start q heap → q 0 = c.s →
      q 2 = c.u 4 + 8#64 → Leads G.p G.lib ⟨0x7bbc43#64, q, g, heap, fs⟩ post) :
    Leads G.p G.lib ⟨0x7bbb13#64, r, f, m, fs⟩ post := by
  have few := fix.few
  have ⟨store', result, list', len', flag'⟩ := regs
  have old := st
  root_open fix st mid
  have number := at_.leaves
  obtain ⟨n, count⟩ : ∃ n, c.txs.length = n + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
  rw [count] at len' number
  xgo_run
  have word {k j : Nat} (lt : k < 2 ^ 63) (small : j < 2 ^ 63) (other : k ≠ j) :
      ¬BitVec.ofNat 64 k = BitVec.ofNat 64 j := fun same => by
    have := congrArg BitVec.toNat same
    simp only [BitVec.toNat_ofNat] at this
    omega
  by_cases single : n = 0
  · subst single
    rw [ite_eq_left rfl]
    refine one _ _ ?_ (by xgo_midway) (by xtx_fact) (by xtx_fact)
    have one : Level 1 (forest (leaves c.witness c.txs)) h := by rwa [count] at level
    rwa [one.one] at old
  rw [ite_eq_right (word (by omega) (by decide) (by omega))]
  xgo_run
  rw [ite_eq_right (word (by omega) (by decide) (by omega))]
  xgo_run
  have parity : (BitVec.setWidth 32 (BitVec.ofNat 64 (n + 1))).getLsbD 0 = false ↔
      (n + 1) % 2 = 0 := by
    rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_ofNat]
    simp only [Nat.zero_lt_succ, decide_true, Bool.true_and, Nat.testBit_eq_decide_div_mod_eq,
      pow_zero, Nat.div_one, decide_eq_false_iff_not]
    omega
  by_cases even : (n + 1) % 2 = 0
  · rw [ite_eq_left (parity.mpr even)]
    exact many d cap _ _ more _ _ m (by omega) (by omega) level (old.cheaper (Nat.le_add_left _ _))
      (by xgo_midway) (by xtx_fact) (by xtx_fact)
  rw [ite_eq_right (parity.not.mpr even)]
  have lt : n < c.txs.length := by omega
  have last : c.txs[n]? = some c.txs[n] := List.getElem?_eq_getElem lt
  have shown : Shown (reads G.p) 8 (c.a + BitVec.ofNat 64 (8 * n), 8) := (fix.items.at_ lt).1
  have within := (fix.items.at_ lt).2.1
  have leaf_at := leaves_at (witness := c.witness) last
  obtain ⟨rest, more_roots, roots⟩ := forest_last (xs := leaves c.witness c.txs)
    (by rw [leaves_length, count]; exact leaf_at) (by rw [leaves_length]; omega)
    (by rw [leaves_length]; omega)
  have pays := idsCost_mem (G := G) (List.mem_of_getElem? last)
  replace old := old.cheaper (e' := e + 2 * G.fee + idCost G c.txs[n]) (by omega)
  rw [roots] at old level
  have filled := level.filled
  replace level := level.again (by omega) more_roots
  have tail (y : Hash256) (d' : Word) (cap' : Nat) (more' : List (Word × Nat)) (q : Nat → Word)
      (g : Flags) (heap : Memory) (eq : leaf c.witness n c.txs[n] = y)
      (mid : Midway G 88 c.u c.start q heap)
      (st : RootState G S c d' cap' (c.txs.length + 1) (carry c.txs.length
        (leaf c.witness n c.txs[n] :: rest) y) more' e heap) :
      Leads G.p G.lib ⟨0x7bbbc5#64, q, g, heap, fs⟩ post := by
    rw [← eq] at st
    have old := st
    root_open fix st mid
    xgo_run 611
    exact many d' cap' _ _ more' _ _ heap (by omega) (by omega) level old (by xgo_midway)
      (by xtx_fact) (by xtx_fact)
  xgo_run
  rw [flag']
  rw [← last_shift] at shown within
  cases w : c.witness
  · rw [ite_eq_left (by decide)]
    xgo_run
    rw [last_shift]
    refine leads_rootAsk (h := c.txs[n].txid) (back := 0x7bbb8c#64) fix
      (old.locals fix code sizes (by region)) (by xgo_midway) (by xtx_fact) (by xgo_side) last
      (by xtx_fact) (.inl ⟨rfl, rfl⟩) ?_
    intro new q g heap mid st shown far value _
    refine leads_rootPut4 fix st mid shown far value filled (by omega) ?_
    intro d' cap' q g heap mid st _
    exact tail _ _ _ _ _ _ _ (leaf_txid w) mid st
  · rw [ite_eq_right (by decide)]
    xgo_run
    rw [last_shift]
    refine leads_rootAsk (h := c.txs[n].wtxid) (back := 0x7bbb45#64) fix
      (old.locals fix code sizes (by region)) (by xgo_midway) (by xtx_fact) (by xgo_side) last
      (by xtx_fact) (.inr ⟨rfl, rfl⟩) ?_
    intro new q g heap mid st shown far value _
    refine leads_rootPut3 fix st mid shown far value filled (by omega) ?_
    intro d' cap' q g heap mid st _
    have code := st.code
    xgo_run 485
    exact tail _ _ _ _ _ _ _ (leaf_wtxid w single) mid st

end BtcLean.Impl.ISA.X86.Chain
