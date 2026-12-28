import BtcLean.Impl.ISA.RV64.Chain.BtcdRootStep

/-!
  # Joining the last roots in btcd's merkle root on RV64

  The number of leaves need not be a power of two. The method calcMerkleRoot then adds
  the root of the smallest tree again, until one root is left. A tree of two or more
  leaves counts as one leaf of the next level.

  Checked claims:
  * `leads_rootShift`: the method finds the level where the number of nodes is odd.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {c : RootCall} {d : Word} {cap count e : Nat}
  {more : List (Word × Nat)} {roots : List Hash256} {h : Hash256} {post : State → Prop}

/-- The method writes the number of nodes to the store. -/
theorem RootState.halved {m : Memory} {n : Nat} (fix : RootRoom G S c)
    (st : RootState G S c d cap count roots more e m) {w : Word} (eq : w = BitVec.ofNat 64 n)
    (jumps : Linked G.p BtcdJumpsRV64.image (Btcd.RiscV.storeLE 8 m (c.s + 24#64) w))
    (code : Linked G.p BtcdMerkleRV64.image (Btcd.RiscV.storeLE 8 m (c.s + 24#64) w))
    (sizes : Linked G.p BtcdSizesRV64.image (Btcd.RiscV.storeLE 8 m (c.s + 24#64) w)) :
    RootState G S c d cap n roots more e (Btcd.RiscV.storeLE 8 m (c.s + 24#64) w) := by
  subst eq
  obtain ⟨-, -, -, -, frame, store, args, fa, sa, -, -, -, -⟩ := fix
  obtain ⟨-, -, -, now, boxes, array, away, small, ⟨data, size, room, leaves, roots'⟩, fit, link',
    self', list, len, flag⟩ := st
  have changes : Changes [(c.sp, 88), (c.s, 32), (d, 32 * cap), (c.sp + 96#64, 72)] m
      (Btcd.RiscV.storeLE 8 m (c.s + 24#64) (BitVec.ofNat 64 n)) := by region
  exact ⟨jumps, code, sizes, now.stores changes, boxes.stores now.able (by region) changes, array,
    away, small, ⟨by tx_fact, by tx_fact, by tx_fact, by tx_fact, roots'.same (n := 32 * cap)
    (by omega) (by omega) (by region)⟩, fit, by tx_fact, by tx_fact, by tx_fact, by tx_fact,
    by tx_fact⟩

set_option maxRecDepth 65536 in
/-- The method halves the number of nodes while it is even. The loop started with `count`
nodes and has halved them `j` times. -/
theorem leads_rootShift {m : Memory} {r : Nat → Word} (fix : RootRoom G S c) (j : Nat)
    (few : j < 64) (big : count < 2 ^ 63) (level : Level (count / 2 ^ j) roots h)
    (st : RootState G S c d cap (count / 2 ^ j) roots more e m) (top : r 2 = c.sp)
    (thread : r 27 = G.thread) (store : r 10 = c.s) (saved : r 5 = BitVec.ofNat 64 count)
    (digit : r 7 = BitVec.ofNat 64 j)
    (next : ∀ i q heap, j ≤ i → count / 2 ^ i % 2 = 1 → Level (count / 2 ^ i) roots h →
      RootState G S c d cap (count / 2 ^ i) roots more e heap → q 2 = c.sp → q 27 = G.thread →
      q 10 = c.s → Leads G.p G.lib ⟨0x2eeab0#64, q, heap⟩ post) :
    Leads G.p G.lib ⟨0x2eea98#64, r, m⟩ post := by
  have own := fix.store
  have code := st.code
  have jumps := st.jumps
  have sizes := st.sizes
  have leaves := st.at_.leaves
  go_run
  by_cases even : count / 2 ^ j % 2 = 0
  swap
  · rw [ite_eq_right ((digit_zero few big).not.mpr even)]
    exact next j _ m le_rfl (by omega) level st (by tx_fact) (by tx_fact) (by tx_fact)
  rw [ite_eq_left ((digit_zero few big).mpr even)]
  go_run 1296
  have some : 0 < count / 2 ^ j := by
    obtain ⟨ys, some, len, -, -⟩ := level
    exact len ▸ List.length_pos_iff.mpr some
  have half : count / 2 ^ j / 2 = count / 2 ^ (j + 1) := by
    rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ]
  have next_few : j + 1 < 64 := by
    by_contra! large
    obtain rfl : j = 63 := by omega
    rw [Nat.div_eq_of_lt big] at some
    exact absurd some (lt_irrefl 0)
  refine leads_rootShift fix (j + 1) next_few big (half ▸ level.half even)
    (st.halved fix ?_ jumps code sizes) (by tx_fact) (by tx_fact) (by tx_fact) (by tx_fact)
    (by tx_fact) fun i q heap le => next i q heap (by omega)
  apply BitVec.eq_of_toNat_eq
  have : count / 2 ^ j ≤ count := Nat.div_le_self _ _
  rw [← half]
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  omega
termination_by count / 2 ^ j
decreasing_by omega

set_option maxRecDepth 65536 in
/-- The method adds the last root again. -/
theorem leads_rootAgain {m : Memory} {r : Nat → Word} {x : Hash256} {rest : List Hash256}
    (fix : RootRoom G S c) (filled : Filled count (x :: rest)) (big : count < 2 ^ 63)
    (st : RootState G S c d cap count (x :: rest) more (e + 2 * G.fee) m) (top : r 2 = c.sp)
    (thread : r 27 = G.thread) (store : r 10 = c.s)
    (next : ∀ d' cap' q heap, RootState G S c d' cap' (count + 1) (carry count (x :: rest) x) more
      e heap → q 2 = c.sp → q 27 = G.thread → q 10 = c.s →
      Leads G.p G.lib ⟨0x2eea7c#64, q, heap⟩ post) :
    Leads G.p G.lib ⟨0x2eeab0#64, r, m⟩ post := by
  have own := fix.store
  have frame := fix.frame
  have args := fix.args
  have ⟨jumps, code, sizes, now, boxes, array, away, small, ⟨data, size, room, leaves, value, _⟩,
    fit, link', self, list, len, flag⟩ := st
  rw [List.length_cons] at size fit
  have few : rest.length < 2 ^ 63 := by omega
  have part := slot_part (d := d) (i := rest.length) fit (by omega)
  have place := slot_owned array (i := rest.length) fit
  have clear : Away (d + BitVec.ofNat 64 (32 * rest.length), 32)
      [(c.sp, 88), (c.s, 32), (c.sp + 96#64, 72)] := fun s mem =>
    apart_parts (away s mem) part .refl
  go_run
  rw [ite_eq_left (by rw [length_pred]; simp only [BitVec.toNat_ofNat]; omega), length_pred]
  go_run 1098
  rw [slot_shift]
  generalize d + BitVec.ofNat 64 (32 * rest.length) = o at part place clear value ⊢
  go_run 1108
  go_copy one
  replace value := value.copy x.length_val.le copy
  replace self : readLE one (c.sp + 128#64) 8 = c.s := by simp only [readMemory]
  replace changes := changes.parts (qs := [(c.sp + 8#64, 80)]) fun u mem =>
    ⟨_, .head _, List.mem_singleton.mp mem ▸ by region⟩
  replace st := st.locals fix jumps code sizes changes
  clear copy changes link' list len flag data size room leaves
  go_run 1190
  go_copy two
  replace value := value.copy x.length_val.le copy
  replace self : readLE two (c.sp + 128#64) 8 = c.s := by simp only [readMemory]
  replace changes := changes.parts (qs := [(c.sp + 8#64, 80)]) fun u mem =>
    ⟨_, .head _, List.mem_singleton.mp mem ▸ by region⟩
  replace st := st.locals fix jumps code sizes changes
  clear copy changes
  go_run
  refine leads_rootAdd fix st (by tx_fact) (by tx_fact) (by simp only [↓readPut]; decide)
    (by tx_fact) value filled big fun d' cap' q heap top thread st same => ?_
  have code := st.code
  have self := st.self
  simp only [↓readPut]
  go_run 1268
  exact next d' cap' _ heap st (by tx_fact) (by tx_fact) (by tx_fact)

set_option maxRecDepth 65536 in
/-- The method joins the last roots until one is left. The bound `t` counts the levels. -/
theorem leads_rootFold {d : Word} {cap count : Nat} {roots : List Hash256} {m : Memory}
    {r : Nat → Word} (fix : RootRoom G S c) (t : Nat) (small : t < 63) (le : count ≤ 2 ^ t)
    (even : count % 2 = 0) (level : Level count roots h)
    (st : RootState G S c d cap count roots more (2 * G.fee * t + e) m) (top : r 2 = c.sp)
    (thread : r 27 = G.thread) (store : r 10 = c.s)
    (next : ∀ d' cap' n e' q heap, RootState G S c d' cap' n [h] more e' heap → q 2 = c.sp →
      q 27 = G.thread → q 10 = c.s → Leads G.p G.lib ⟨0x2eea7c#64, q, heap⟩ post) :
    Leads G.p G.lib ⟨0x2eea7c#64, r, m⟩ post := by
  have pow : 2 ^ t < 2 ^ 63 := Nat.pow_lt_pow_right (by decide) small
  rcases roots with _ | ⟨x, _ | ⟨y, rest⟩⟩
  · exact absurd rfl level.some
  · exact next d cap count _ r m (level.root ▸ st) top thread store
  have own := fix.store
  have code := st.code
  have jumps := st.jumps
  have sizes := st.sizes
  have few : (x :: y :: rest).length ≤ 63 := level.filled.few (by omega)
  have size := st.at_.len
  have leaves := st.at_.leaves
  rw [List.length_cons, List.length_cons] at size few
  go_run
  have many : ¬(BitVec.ofNat 64 (rest.length + 1 + 1)).toInt ≤ 1 := by
    simp only [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat]
    omega
  rw [ite_eq_right many]
  go_run 1296
  rw [← Nat.div_one count, ← pow_zero 2] at level st
  refine leads_rootShift fix 0 (by decide) (by omega) level st (by tx_fact) (by tx_fact)
    (by tx_fact) (by tx_fact) (by tx_fact) fun i q heap _ odd level st top thread store => ?_
  clear code jumps sizes
  have early : i ≠ 0 := by
    rintro rfl
    rw [pow_zero, Nat.div_one] at odd
    omega
  generalize lower : count / 2 ^ i = n at odd level st
  obtain ⟨t, rfl⟩ : ∃ u, t = u + 1 := Nat.exists_eq_succ_of_ne_zero (by
    rintro rfl
    obtain ⟨ys, some, len, -, -⟩ := level
    have : 0 < n := len ▸ List.length_pos_iff.mpr some
    have : count / 2 ^ i ≤ count := Nat.div_le_self _ _
    omega)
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
  rw [Nat.mul_succ] at st
  refine leads_rootAgain fix level.filled (by omega) (st.cheaper (e' := 2 * G.fee * t + e +
    2 * G.fee) (by omega)) top thread store fun d' cap' q heap st top thread store => ?_
  exact leads_rootFold fix t (by omega) below (by omega) (level.again odd (by simp)) st top thread
    store next
termination_by t

end BtcLean.Impl.ISA.RV64.Chain
