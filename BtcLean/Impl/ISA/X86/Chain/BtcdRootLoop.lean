import BtcLean.Impl.ISA.BlockRules.Leaves
import BtcLean.Impl.ISA.X86.Chain.BtcdRootPut

/-!
  # The loop over the transactions in btcd's merkle root on x86-64

  Checked claims:
  * `leads_rootLoop`: at the end the store has the roots of all ids.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Given)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

/-- This pays for the ids of these transactions and for adding them to the store. -/
def idsCost (G : Program) (txs : List Tx) : Nat :=
  (txs.map fun tx => idCost G tx + 2 * G.fee).sum

/-- The registers of the method between two steps of its loop. -/
structure RootRegisters (c : RootCall) (q : Nat → Word) : Prop where
  /-- The store. -/
  store : q 0 = c.s
  /-- The place of the result. -/
  result : q 2 = c.u 4 + 8#64
  /-- The array of the transactions. -/
  list : q 3 = c.a
  /-- The number of transactions. -/
  len : q 1 = BitVec.ofNat 64 c.txs.length
  /-- The flag. -/
  flag : (q 6).setWidth 8 = if c.witness then 1#8 else 0#8

variable {G : Program} {S : Given} {c : RootCall} {d : Word} {cap e : Nat}
  {more : List (Word × Nat)} {m : Memory} {r : Nat → Word} {f : Flags} {fs : Word}
  {post : State → Prop}

/-- Four cleared words are the hash zero. -/
theorem zero_words {b : Word} (one : readLE m b 8 = 0#64) (two : readLE m (b + 8#64) 8 = 0#64)
    (three : readLE m (b + 16#64) 8 = 0#64) (four : readLE m (b + 24#64) 8 = 0#64) :
    Symbolic.Bytes m b (0 : Hash256).bytes := by
  have clear : Symbolic.Bytes (fun _ => 0) 0#64 (0 : Hash256).bytes := by
    rw [hash_zero]
    intro i lt
    rw [List.getElem_replicate]
    rfl
  exact Bytes.words clear (0 : Hash256).length_val one two three four

/-- The code computes the address of a pointer in the array. -/
theorem item_shift (a : Word) (i : Nat) :
    a + BitVec.ofNat 64 i <<< 3 = a + BitVec.ofNat 64 (8 * i) := by
  have two : BitVec.ofNat 64 i <<< 3 = BitVec.ofNat 64 (8 * i) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    omega
  rw [two]

/-- The flag as a number of 32 bits. -/
theorem flag_byte (w : Bool) : BitVec.setWidth 8 (if w then 1#64 else 0#64) =
    if w then 1#8 else 0#8 := by cases w <;> rfl

set_option maxRecDepth 65536 in
/-- The method goes to the next transaction. -/
theorem leads_rootNext {count i : Nat} {roots : List Hash256} (fix : RootRoom G S c)
    (st : RootState G S c d cap count roots more e m) (mid : Midway G 88 c.u c.start r m)
    (index : readLE m (c.u 4 + 18446744073709551600#64) 8 = BitVec.ofNat 64 i)
    (next : ∀ q g, Midway G 88 c.u c.start q m → RootRegisters c q →
      q 7 = BitVec.ofNat 64 (i + 1) → Leads G.p G.lib ⟨0x7b6c31#64, q, g, m, fs⟩ post) :
    Leads G.p G.lib ⟨0x7b6c04#64, r, f, m, fs⟩ post := by
  root_open fix st mid
  xgo_run 113
  refine next _ _ (by xgo_midway) ⟨by xtx_fact, by xtx_fact, by xtx_fact, by xtx_fact, ?_⟩
    (by simp only [↓readPut, BitVec.ofNat_add])
  simp only [↓readPut]
  cases c.witness <;> rfl

set_option maxRecDepth 65536 in
/-- The loop has added the first `i` ids. -/
theorem leads_rootLoop {d : Word} {cap : Nat} {more : List (Word × Nat)} {m : Memory}
    {r : Nat → Word} {f : Flags} (fix : RootRoom G S c) (i : Nat) (le : i ≤ c.txs.length)
    (st : RootState G S c d cap i (forest ((leaves c.witness c.txs).take i)) more
      (idsCost G (c.txs.drop i) + e) m) (mid : Midway G 88 c.u c.start r m)
    (regs : RootRegisters c r) (index : r 7 = BitVec.ofNat 64 i)
    (next : ∀ d' cap' more' q g heap, Midway G 88 c.u c.start q heap → RootRegisters c q →
      RootState G S c d' cap' c.txs.length (forest (leaves c.witness c.txs)) more' e heap →
      Leads G.p G.lib ⟨0x7b6cf3#64, q, g, heap, fs⟩ post) :
    Leads G.p G.lib ⟨0x7b6c31#64, r, f, m, fs⟩ post := by
  have few := fix.few
  have ⟨store', result, list', len', flag'⟩ := regs
  have old := st
  root_open fix st mid
  xgo_run
  rcases Nat.eq_or_lt_of_le le with rfl | lt
  · rw [ite_eq_left (by rfl)]
    rw [List.take_of_length_le leaves_length.le, List.drop_length] at old
    exact next d cap more _ _ m (by xgo_midway) ⟨by xtx_fact, by xtx_fact, by xtx_fact,
      by xtx_fact, by simpa only [↓readPut] using flag'⟩ (by simpa [idsCost] using old)
  have low : ¬(BitVec.ofNat 64 c.txs.length).toInt ≤ (BitVec.ofNat 64 i).toInt := by
    simp only [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat]
    omega
  rw [ite_eq_right low]
  xgo_run
  have one : c.txs[i]? = some c.txs[i] := List.getElem?_eq_getElem lt
  have shown : Shown (reads G.p) 8 (c.a + BitVec.ofNat 64 (8 * i), 8) := (fix.items.at_ lt).1
  have own := (fix.items.at_ lt).2.1
  rw [← item_shift] at shown own
  have filled : Filled i (forest ((leaves c.witness c.txs).take i)) :=
    ⟨_, by simp only [List.length_take, leaves_length]; omega, rfl⟩
  have grown := forest_take (leaves_at (witness := c.witness) one)
  have paid : idsCost G (c.txs.drop i) + e =
      idsCost G (c.txs.drop (i + 1)) + e + 2 * G.fee + idCost G c.txs[i] := by
    rw [List.drop_eq_getElem_cons lt, idsCost, List.map_cons, List.sum_cons, ← idsCost]
    omega
  rw [paid] at old
  have mid : Midway G 88 c.u c.start r (Btcd.RiscV.storeLE 8 m (c.u 4 + 18446744073709551600#64)
    (BitVec.ofNat 64 i)) := by xgo_midway
  have st := old.locals fix code sizes (heap := Btcd.RiscV.storeLE 8 m
    (c.u 4 + 18446744073709551600#64) (BitVec.ofNat 64 i)) (by region)
  have start : readLE (Btcd.RiscV.storeLE 8 m (c.u 4 + 18446744073709551600#64) (BitVec.ofNat 64 i))
      (c.u 4 + 18446744073709551600#64) 8 = BitVec.ofNat 64 i := by simp only [readMemory]
  generalize Btcd.RiscV.storeLE 8 m (c.u 4 + 18446744073709551600#64) (BitVec.ofNat 64 i) = m'
    at st mid start ⊢
  clear old now boxes array away small at_ fit self list len flag top_now base_now thread_now
    low_now high_now forward_now back saved still skirts code sizes frame below top thread store
    args fa sa
  have tail (y : Hash256) (d' : Word) (cap' : Nat) (more' : List (Word × Nat)) (q : Nat → Word)
      (g : Flags) (heap : Memory) (eq : leaf c.witness i c.txs[i] = y)
      (mid : Midway G 88 c.u c.start q heap) (st : RootState G S c d' cap' (i + 1)
        (carry i (forest ((leaves c.witness c.txs).take i)) y)
        more' (idsCost G (c.txs.drop (i + 1)) + e) heap)
      (same : readLE heap (c.u 4 + 18446744073709551600#64) 8 = BitVec.ofNat 64 i) :
      Leads G.p G.lib ⟨0x7b6c04#64, q, g, heap, fs⟩ post := by
    rw [← eq, grown] at st
    exact leads_rootNext fix st mid same fun q g mid regs index =>
      leads_rootLoop fix (i + 1) lt st mid regs index next
  have old := st
  have mid' := mid
  root_open fix st mid
  rw [flag']
  cases w : c.witness
  · rw [ite_eq_left (by decide)]
    xgo_run
    rw [item_shift]
    refine leads_rootAsk (h := c.txs[i].txid) (back := 0x7b6cb5#64) fix
      (old.locals fix code sizes (by region)) (by xgo_midway) (by xtx_fact) (by xgo_side) one
      (by xtx_fact) (.inl ⟨rfl, rfl⟩) ?_
    intro new q g heap mid st shown far value same
    refine leads_rootPut2 fix st mid shown far value filled (by omega) ?_
    intro d' cap' q g heap mid st same'
    have code := st.code
    xgo_run 68
    exact tail _ _ _ _ _ _ _ (leaf_txid w) mid st
      ((same'.trans same).trans (by simpa only [readMemory] using start))
  · rw [ite_eq_right (by decide)]
    by_cases first : i = 0
    · subst first
      xgo_run
      refine leads_rootAdd (y := 0) (e := idsCost G (c.txs.drop (0 + 1)) + e)
        (back := 0x7b6ca7#64) fix ((old.cheaper (by omega)).locals fix code sizes (by region))
        (by xgo_midway) (by xtx_fact) (by xtx_fact) (by xgo_side)
        (zero_words ?_ ?_ ?_ ?_) filled (by decide) ?_
      iterate 4
        · simp only [readMemory, addLiterals, BitVec.add_assoc]
      intro d' cap' q g heap mid st same
      have code := st.code
      xgo_run 68
      exact tail _ _ _ _ _ _ _ (leaf_zero w) mid st
        (same.trans (by simpa only [readMemory] using start))
    have some : BitVec.ofNat 64 i ≠ 0#64 := by
      intro zero
      have := congrArg BitVec.toNat zero
      simp only [BitVec.toNat_ofNat] at this
      omega
    xgo_run
    rw [ite_eq_right some]
    xgo_run
    rw [flag', w, ite_eq_right (by decide)]
    xgo_run
    rw [item_shift]
    refine leads_rootAsk (h := c.txs[i].wtxid) (back := 0x7b6c58#64) fix
      (old.locals fix code sizes (by region)) (by xgo_midway) (by xtx_fact) (by xgo_side) one
      (by xtx_fact) (.inr ⟨rfl, rfl⟩) ?_
    intro new q g heap mid st shown far value same
    refine leads_rootPut1 fix st mid shown far value filled (by omega) ?_
    intro d' cap' q g heap mid st same'
    have code := st.code
    xgo_run 68
    exact tail _ _ _ _ _ _ _ (leaf_wtxid w first) mid st
      ((same'.trans same).trans (by simpa only [readMemory] using start))
termination_by c.txs.length - i

end BtcLean.Impl.ISA.X86.Chain
