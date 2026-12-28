import BtcLean.Impl.ISA.BlockRules.Leaves
import BtcLean.Impl.ISA.RV64.Chain.BtcdRootPut

/-!
  # The loop over the transactions in btcd's merkle root on RV64

  Checked claims:
  * `leads_rootLoop`: at the end the store has the roots of all ids.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

/-- This pays for the ids of these transactions and for adding them to the store. -/
def idsCost (G : Program) (txs : List Tx) : Nat :=
  (txs.map fun tx => idCost G tx + 2 * G.fee).sum

/-- The registers of the method between two steps of its loop. -/
structure RootRegisters (G : Program) (c : RootCall) (q : Nat → Word) : Prop where
  /-- The stack pointer. -/
  top : q 2 = c.sp
  /-- The goroutine. -/
  thread : q 27 = G.thread
  /-- The store. -/
  store : q 10 = c.s
  /-- The array of the transactions. -/
  list : q 11 = c.a
  /-- The number of transactions. -/
  len : q 12 = BitVec.ofNat 64 c.txs.length
  /-- The flag. -/
  flag : q 14 = if c.witness then 1#64 else 0#64

variable {G : Program} {S : Given} {c : RootCall} {d : Word} {cap e : Nat}
  {more : List (Word × Nat)} {m : Memory} {r : Nat → Word} {post : State → Prop}

/-- Cleared memory has the hash zero. -/
theorem zero_bytes {a : Word} (zeros : Zeros m a 32) :
    Symbolic.Bytes m a (0 : Hash256).bytes := by
  rw [hash_zero]
  intro i lt
  rw [List.getElem_replicate]
  exact zeros i (by simpa using lt)

/-- The code computes the address of a pointer in the array. -/
theorem item_shift (a : Word) (i : Nat) :
    BitVec.ofNat 64 i <<< 3 + a = a + BitVec.ofNat 64 (8 * i) := by
  have two : BitVec.ofNat 64 i <<< 3 = BitVec.ofNat 64 (8 * i) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    omega
  rw [two, BitVec.add_comm]

set_option maxRecDepth 65536 in
/-- The method goes to the next transaction. -/
theorem leads_rootNext {count i : Nat} {roots : List Hash256} (fix : RootRoom G S c)
    (st : RootState G S c d cap count roots more e m) (top : r 2 = c.sp) (thread : r 27 = G.thread)
    (index : readLE m (c.sp + 80#64) 8 = BitVec.ofNat 64 i)
    (next : ∀ q, RootRegisters G c q → q 5 = BitVec.ofNat 64 (i + 1) →
      Leads G.p G.lib ⟨0x2ee608#64, q, m⟩ post) :
    Leads G.p G.lib ⟨0x2ee5f8#64, r, m⟩ post := by
  have frame := fix.frame
  have args := fix.args
  have ⟨jumps, code, sizes, now, boxes, array, away, small, at_, fit, link', self', list', len',
    flag'⟩ := st
  go_run 128
  exact next _ ⟨by tx_fact, by tx_fact, by tx_fact, by tx_fact, by tx_fact, by tx_fact⟩
    (by simp only [↓readPut, BitVec.ofNat_add])

set_option maxRecDepth 65536 in
/-- The loop has added the first `i` ids. -/
theorem leads_rootLoop {d : Word} {cap : Nat} {more : List (Word × Nat)} {m : Memory}
    {r : Nat → Word} (fix : RootRoom G S c) (i : Nat) (le : i ≤ c.txs.length)
    (st : RootState G S c d cap i (forest ((leaves c.witness c.txs).take i)) more
      (idsCost G (c.txs.drop i) + e) m) (regs : RootRegisters G c r)
    (index : r 5 = BitVec.ofNat 64 i)
    (next : ∀ d' cap' more' q heap, RootRegisters G c q →
      RootState G S c d' cap' c.txs.length (forest (leaves c.witness c.txs)) more' e heap →
      Leads G.p G.lib ⟨0x2ee7c4#64, q, heap⟩ post) :
    Leads G.p G.lib ⟨0x2ee608#64, r, m⟩ post := by
  have frame := fix.frame
  have args := fix.args
  have few := fix.few
  have ⟨top, thread, store, list, len, flag⟩ := regs
  have ⟨jumps, code, sizes, now, boxes, array, away, small, at_, fit, link', self', list', len',
    flag'⟩ := st
  go_run
  rcases Nat.eq_or_lt_of_le le with rfl | lt
  · rw [ite_eq_left (by rfl)]
    rw [List.take_of_length_le leaves_length.le, List.drop_length] at st
    exact next d cap more r m regs (by simpa [idsCost] using st)
  have low : ¬(BitVec.ofNat 64 c.txs.length).toInt ≤ (BitVec.ofNat 64 i).toInt := by
    have := fix.few
    simp only [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat]
    omega
  rw [ite_eq_right low]
  go_run
  have one : c.txs[i]? = some c.txs[i] := List.getElem?_eq_getElem lt
  have shown := (fix.items.at_ lt).1
  have own := (fix.items.at_ lt).2.1
  have filled : Filled i (forest ((leaves c.witness c.txs).take i)) :=
    ⟨_, by simp only [List.length_take, leaves_length]; omega, rfl⟩
  have grown := forest_take (leaves_at (witness := c.witness) one)
  have paid : idsCost G (c.txs.drop i) + e =
      idsCost G (c.txs.drop (i + 1)) + e + 2 * G.fee + idCost G c.txs[i] := by
    rw [List.drop_eq_getElem_cons lt, idsCost, List.map_cons, List.sum_cons, ← idsCost]
    omega
  rw [paid] at st
  replace st := st.locals fix jumps code sizes (by region)
  have saved : readLE (Btcd.RiscV.storeLE 8 m (c.sp + 80#64) (BitVec.ofNat 64 i))
      (c.sp + 80#64) 8 = BitVec.ofNat 64 i := by simp only [readMemory]
  generalize Btcd.RiscV.storeLE 8 m (c.sp + 80#64) (BitVec.ofNat 64 i) = m'
    at st saved jumps code sizes ⊢
  have tail (y : Hash256) (d' : Word) (cap' : Nat) (more' : List (Word × Nat)) (q : Nat → Word)
      (heap : Memory) (eq : leaf c.witness i c.txs[i] = y) (top : q 2 = c.sp)
      (thread : q 27 = G.thread) (st : RootState G S c d' cap' (i + 1)
        (carry i (forest ((leaves c.witness c.txs).take i)) y)
        more' (idsCost G (c.txs.drop (i + 1)) + e) heap)
      (same : readLE heap (c.sp + 80#64) 8 = BitVec.ofNat 64 i) :
      Leads G.p G.lib ⟨0x2ee5f8#64, q, heap⟩ post := by
    rw [← eq, grown] at st
    exact leads_rootNext fix st top thread same fun q regs index =>
      leads_rootLoop fix (i + 1) lt st regs index next
  have still := st.now.world.still
  clear now boxes at_ link' self' list' len' flag' next grown
  cases w : c.witness
  · rw [ite_eq_left (by decide)]
    go_run 392
    rw [item_shift]
    go_run
    refine leads_rootAsk (h := c.txs[i].txid) fix st (by tx_fact) (by tx_fact)
      (by simp only [↓readPut]; decide) one (by tx_fact) (.inl ⟨rfl, rfl⟩) ?_
    intro new q heap top thread st shown held away value same
    simp only [↓readPut]
    refine leads_rootPut2 fix st top thread shown away value filled (by omega) ?_
    intro d' cap' q heap top thread st same'
    have code := st.code
    go_run 112
    exact tail _ _ _ _ _ _ (leaf_txid w) top thread st ((same'.trans same).trans saved)
  · rw [ite_eq_right (by decide)]
    by_cases first : i = 0
    · subst first
      go_run 342
      go_zero heap
      replace saved : readLE heap (c.sp + 80#64) 8 = BitVec.ofNat 64 0 := by
        simp only [readMemory]
      replace changes := changes.parts (qs := [(c.sp + 8#64, 80)]) fun u mem =>
        ⟨_, .head _, List.mem_singleton.mp mem ▸ by region⟩
      replace st := st.locals fix jumps code sizes changes
      go_run
      refine leads_rootAdd (y := 0) (e := idsCost G (c.txs.drop (0 + 1)) + e) fix
        (st.cheaper (by omega)) (by tx_fact) (by tx_fact) (by simp only [↓readPut]; decide)
        (by tx_fact) ?_ filled (by decide) ?_
      · exact zero_bytes zeros
      intro d' cap' q heap top thread st same
      have code := st.code
      simp only [↓readPut]
      go_run 112
      exact tail _ _ _ _ _ _ (leaf_zero w) top thread st (same.trans saved)
    have some : BitVec.ofNat 64 i ≠ 0#64 := by
      intro zero
      have := congrArg BitVec.toNat zero
      simp only [BitVec.toNat_ofNat] at this
      omega
    go_run
    rw [ite_eq_right some]
    go_run 154
    rw [item_shift]
    go_run
    refine leads_rootAsk (h := c.txs[i].wtxid) fix st (by tx_fact) (by tx_fact)
      (by simp only [↓readPut]; decide) one (by tx_fact) (.inr ⟨rfl, rfl⟩) ?_
    intro new q heap top thread st shown held away value same
    simp only [↓readPut]
    refine leads_rootPut1 fix st top thread shown away value filled (by omega) ?_
    intro d' cap' q heap top thread st same'
    have code := st.code
    go_run 112
    exact tail _ _ _ _ _ _ (leaf_wtxid w first) top thread st
      ((same'.trans same).trans saved)
termination_by c.txs.length - i

end BtcLean.Impl.ISA.RV64.Chain
