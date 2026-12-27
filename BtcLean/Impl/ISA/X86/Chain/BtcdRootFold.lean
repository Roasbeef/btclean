import BtcLean.Impl.ISA.X86.Chain.BtcdRootStep

/-!
  # Joining the last roots in btcd's merkle root on x86-64

  The number of leaves need not be a power of two. The method calcMerkleRoot then adds
  the root of the smallest tree again, until one root is left. A tree of two or more
  leaves counts as one leaf of the next level.

  Checked claims:
  * `leads_rootShift`: the method finds the level where the number of nodes is odd.
  * `leads_rootFold`: at the end one root is left.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Given)
open BtcLean.Impl.ISA.RV64.Chain (slot_part slot_owned slot_shift length_pred)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {c : RootCall} {d : Word} {cap count e : Nat}
  {more : List (Word × Nat)} {roots : List Hash256} {h : Hash256} {f : Flags} {fs : Word}
  {post : State → Prop}

/-- The method writes the number of nodes to the store. -/
theorem RootState.halved {m : Memory} {n : Nat} (fix : RootRoom G S c)
    (st : RootState G S c d cap count roots more e m) {w : Word} (eq : w = BitVec.ofNat 64 n)
    (code : Linked G.p BtcdMerkleAMD64.image (Btcd.RiscV.storeLE 8 m (c.s + 24#64) w))
    (sizes : Linked G.p BtcdSizesAMD64.image (Btcd.RiscV.storeLE 8 m (c.s + 24#64) w)) :
    RootState G S c d cap n roots more e (Btcd.RiscV.storeLE 8 m (c.s + 24#64) w) := by
  subst eq
  have fa := fix.frame_away
  have sa := fix.store_away
  obtain ⟨-, -, now, boxes, array, away, small, ⟨data, size, room, leaves, roots'⟩, fit, self',
    list, len, flag⟩ := st
  have changes : Changes (rootRanges (c.u 4) c.s d cap) m
      (Btcd.RiscV.storeLE 8 m (c.s + 24#64) (BitVec.ofNat 64 n)) := by region
  exact ⟨code, sizes, now.stores changes, boxes.stores now.able (by region) changes, array,
    away, small, ⟨by xtx_fact, by xtx_fact, by xtx_fact, by xtx_fact, roots'.same (n := 32 * cap)
    (by omega) (by omega) (by region)⟩, fit, by xtx_fact, by xtx_fact, by xtx_fact, by xtx_fact⟩

set_option maxRecDepth 65536 in
/-- The method halves the number of nodes while it is even. The loop started with `count`
nodes and has halved them `j` times. The bound `t` ends the recursion. -/
theorem leads_rootShift {m : Memory} {r : Nat → Word} {f : Flags} (fix : RootRoom G S c) (t j : Nat)
    (le : count / 2 ^ j ≤ t) (few : j < 64) (big : count < 2 ^ 63)
    (level : Level (count / 2 ^ j) roots h)
    (st : RootState G S c d cap (count / 2 ^ j) roots more e m) (mid : Midway G 88 c.u c.start r m)
    (store' : r 0 = c.s) (result : r 2 = c.u 4 + 8#64) (saved_ : r 3 = BitVec.ofNat 64 count)
    (digit : r 1 = BitVec.ofNat 64 j)
    (next : ∀ i q g heap, j ≤ i → count / 2 ^ i % 2 = 1 → Level (count / 2 ^ i) roots h →
      RootState G S c d cap (count / 2 ^ i) roots more e heap → Midway G 88 c.u c.start q heap →
      q 0 = c.s → q 2 = c.u 4 + 8#64 → Leads G.p G.lib ⟨0x7b6e5a#64, q, g, heap, fs⟩ post) :
    Leads G.p G.lib ⟨0x7b6e45#64, r, f, m, fs⟩ post := by
  have some : 0 < count / 2 ^ j := by
    obtain ⟨ys, some, len, -, -⟩ := level
    exact len ▸ List.length_pos_iff.mpr some
  induction t generalizing j m r f with
  | zero => omega
  | succ t ih =>
  have old := st
  root_open fix st mid
  have leaves := at_.leaves
  xgo_run
  by_cases even : count / 2 ^ j % 2 = 0
  swap
  · rw [ite_eq_right ((digit_zero few big).not.mpr even)]
    exact next j _ _ m le_rfl (by omega) level old (by xgo_midway) (by xtx_fact) (by xtx_fact)
  rw [ite_eq_left ((digit_zero few big).mpr even)]
  xgo_run 645
  have half : count / 2 ^ j / 2 = count / 2 ^ (j + 1) := by
    rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ]
  have next_few : j + 1 < 64 := by
    by_contra! large
    obtain rfl : j = 63 := by omega
    rw [Nat.div_eq_of_lt big] at some
    exact absurd some (lt_irrefl 0)
  refine ih (j + 1) (by omega) next_few (half ▸ level.half even) (old.halved fix ?_ code sizes)
    (by xgo_midway) (by xtx_fact) (by xtx_fact) (by xtx_fact) ?_
    (fun i q g heap le => next i q g heap (by omega)) (by omega)
  · apply BitVec.eq_of_toNat_eq
    have : count / 2 ^ j ≤ count := Nat.div_le_self _ _
    rw [← half]
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    omega
  · simp only [↓readPut]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega

set_option maxRecDepth 65536 in
/-- The method adds the last root again. -/
theorem leads_rootAgain {m : Memory} {r : Nat → Word} {x : Hash256} {rest : List Hash256}
    (fix : RootRoom G S c) (filled : Filled count (x :: rest)) (big : count < 2 ^ 63)
    (st : RootState G S c d cap count (x :: rest) more (e + 2 * G.fee) m)
    (mid : Midway G 88 c.u c.start r m) (store' : r 0 = c.s)
    (next : ∀ d' cap' q g heap, RootState G S c d' cap' (count + 1) (carry count (x :: rest) x) more
      e heap → Midway G 88 c.u c.start q heap → q 0 = c.s → q 2 = c.u 4 + 8#64 →
      Leads G.p G.lib ⟨0x7b6e23#64, q, g, heap, fs⟩ post) :
    Leads G.p G.lib ⟨0x7b6e5a#64, r, f, m, fs⟩ post := by
  have old := st
  root_open fix st mid
  obtain ⟨data, size, room, leaves, value, _⟩ := at_
  rw [List.length_cons] at size fit
  have few : rest.length < 2 ^ 63 := by omega
  have part := slot_part (d := d) (i := rest.length) fit (by omega)
  have place := slot_owned array (i := rest.length) fit
  have clear : Away (d + BitVec.ofNat 64 (32 * rest.length), 32)
      [(c.u 4 + 18446744073709551520#64, 96), (c.s, 32), (c.u 4 + 8#64, 72), (c.u 4, 8)] :=
    fun s mem => apart_parts (away s mem) part .refl
  xgo_run
  rw [length_pred]
  have inside :
      (BitVec.ofNat 64 rest.length).toNat < (BitVec.ofNat 64 (rest.length + 1)).toNat := by
    simp only [BitVec.toNat_ofNat]
    omega
  rw [ite_eq_left inside]
  xgo_run 549
  rw [BitVec.add_comm d, slot_shift]
  generalize d + BitVec.ofNat 64 (32 * rest.length) = o at part place clear value ⊢
  xgo_run
  refine leads_rootAdd (back := 0x7b6e16#64) fix (old.locals fix code sizes (by region))
    (by xgo_midway) (by xtx_fact) (by xtx_fact) (by xgo_side)
    (by xgo_hash value with x.length_val) filled big fun d' cap' q g heap mid st same => ?_
  have old := st
  root_open fix st mid
  xgo_run 611
  exact next d' cap' _ _ heap old (by xgo_midway) (by xtx_fact) (by xtx_fact)

set_option maxRecDepth 65536 in
/-- The method joins the last roots until one is left. The bound `t` counts the levels. -/
theorem leads_rootFold {d : Word} {cap count : Nat} {roots : List Hash256} {m : Memory}
    {r : Nat → Word} {f : Flags} (fix : RootRoom G S c) (t : Nat) (small : t < 63)
    (le : count ≤ 2 ^ t) (even : count % 2 = 0) (level : Level count roots h)
    (st : RootState G S c d cap count roots more (2 * G.fee * t + e) m)
    (mid : Midway G 88 c.u c.start r m) (store' : r 0 = c.s) (result : r 2 = c.u 4 + 8#64)
    (next : ∀ d' cap' n e' q g heap, RootState G S c d' cap' n [h] more e' heap →
      Midway G 88 c.u c.start q heap → q 0 = c.s → q 2 = c.u 4 + 8#64 →
      Leads G.p G.lib ⟨0x7b6e23#64, q, g, heap, fs⟩ post) :
    Leads G.p G.lib ⟨0x7b6e23#64, r, f, m, fs⟩ post := by
  induction t generalizing d cap count roots m r f with
  | zero =>
    rcases roots with _ | ⟨x, _ | ⟨y, rest⟩⟩
    · exact absurd rfl level.some
    · exact next d cap count _ r f m (level.root ▸ st) mid store' result
    obtain ⟨ys, some, len, -, -⟩ := level
    have := List.length_pos_iff.mpr some
    simp only [pow_zero] at le
    omega
  | succ t ih =>
  have pow : 2 ^ (t + 1) < 2 ^ 63 := Nat.pow_lt_pow_right (by decide) small
  rcases roots with _ | ⟨x, _ | ⟨y, rest⟩⟩
  · exact absurd rfl level.some
  · exact next d cap count _ r f m (level.root ▸ st) mid store' result
  have old := st
  root_open fix st mid
  have few : (x :: y :: rest).length ≤ 63 := level.filled.few (by omega)
  have size := at_.len
  have leaves := at_.leaves
  rw [List.length_cons, List.length_cons] at size few
  xgo_run
  have many : ¬(BitVec.ofNat 64 (rest.length + 1 + 1)).toInt ≤ 1 := by
    simp only [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat]
    omega
  rw [ite_eq_right many]
  xgo_run 645
  rw [Nat.mul_succ] at old
  rw [← Nat.div_one count, ← pow_zero 2] at level old
  refine leads_rootShift fix _ 0 le_rfl (by decide) (by omega) level old (by xgo_midway)
    (by xtx_fact) (by xtx_fact) (by xtx_fact) (by xtx_fact)
    fun i q g heap _ odd level st mid store' result => ?_
  have early : i ≠ 0 := by
    rintro rfl
    rw [pow_zero, Nat.div_one] at odd
    omega
  generalize lower : count / 2 ^ i = n at odd level st
  have half : n ≤ 2 ^ t := by
    rw [← lower]
    refine (Nat.div_le_div_left (Nat.pow_le_pow_right (by decide) (by omega : 1 ≤ i))
      (by decide)).trans ?_
    rw [Nat.pow_succ] at le
    omega
  have rest_even : t = 0 ∨ 2 ^ t % 2 = 0 := by
    rcases t with _ | t
    · exact .inl rfl
    · exact .inr (by rw [Nat.pow_succ]; omega)
  have below : n + 1 ≤ 2 ^ t := by
    rcases rest_even with rfl | even
    · obtain rfl : n = 1 := by simp at half; omega
      cases level.one
    · omega
  rw [Nat.pow_succ] at pow
  refine leads_rootAgain fix level.filled (by omega) (st.cheaper (e' := 2 * G.fee * t + e +
    2 * G.fee) (by omega)) mid store' fun d' cap' q g heap st mid store' result => ?_
  exact ih (by omega) below (by omega) (level.again odd (by simp)) st mid store' result

end BtcLean.Impl.ISA.X86.Chain
