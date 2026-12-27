import BtcLean.Impl.ISA.RV64.Chain.BtcdMerkleAdd

/-!
  # Adding a hash to the merkle store of btcd on RV64

  The method `add` looks at the binary digits of the number of leaves. Each
  digit one stands for the root of a full tree. The method joins the new hash
  with these roots until it finds a digit zero.

  Checked claims:
  * `leads_merkleAdd`: the store gets the roots that `carry` computes. By
    `carry_forest` they are the roots of the list with one more hash.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {u r : Nat → Word} {start m : Memory} {s d : Word}
  {cap n k cost : Nat} {roots : List Hash256} {y : Hash256} {writes new : List (Word × Nat)}
  {pc : Word} {out : (Nat → Word) → Memory → Prop}

/-- The code looks at one binary digit. -/
theorem digit_zero {h : Nat} (few : h < 64) (big : n < 2 ^ 63) :
    (BitVec.ofNat 64 n >>> (BitVec.ofNat 64 h &&& 63#64).toNat &&&
        0#64 - if (BitVec.ofNat 64 h &&& 255#64).toNat < 64 then 1#64 else 0#64) &&& 1#64 =
      0#64 ↔ n / 2 ^ h % 2 = 0 := by
  have low : (BitVec.ofNat 64 h &&& 63#64).toNat = h := by
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact Nat.and_two_pow_sub_one_eq_mod h 6 ▸ Nat.mod_eq_of_lt few
  have low' : (BitVec.ofNat 64 h &&& 255#64).toNat = h := by
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact Nat.and_two_pow_sub_one_eq_mod h 8 ▸ Nat.mod_eq_of_lt (by omega)
  have ones (x : Word) : x &&& (0#64 - 1#64) = x := by
    rw [show 0#64 - 1#64 = BitVec.allOnes 64 from rfl, BitVec.and_allOnes]
  rw [low, low', ite_eq_left few, ones]
  have value : (BitVec.ofNat 64 n >>> h &&& 1#64).toNat = n / 2 ^ h % 2 := by
    rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.shiftRight_eq_div_pow]
    exact Nat.and_one_is_mod _
  constructor
  · intro eq
    rw [← value, eq]
    rfl
  · intro eq
    exact BitVec.eq_of_toNat_eq (value.trans eq)

set_option maxRecDepth 65536 in
/-- The loop joins the new hash with the last roots. The method was entered with
`n` leaves. The loop has looked at `h` binary digits of this number. -/
theorem leads_addLoop (rt : Runtime G) (msg : MessageLibrary G) (types : BtcdTypes S)
    (types' : MerkleTypes S) (room : AddRoom G (u 2) s d cap) (roots : List Hash256)
    (thread' : u 27 = G.thread) (link : (u 1).toNat % 2 = 0) (big : n < 2 ^ 63) {h l : Nat}
    (few : h < 64) (digits : l = n / 2 ^ h) (filled : Filled l roots)
    (jumps : Linked G.p BtcdJumpsRV64.image m) (code : Linked G.p BtcdMerkleRV64.image m)
    (now : Now G S ⟨u 2, writes, cost, start⟩ (u 2 + 18446744073709551456#64) (G.deep + 104)
      (merkleAddRanges (u 2) s d cap) (merkleAddRanges (u 2) s d cap) [] k m)
    (top : r 2 = u 2 + 18446744073709551456#64) (thread : r 27 = G.thread)
    (back : readLE m (u 2 + 18446744073709551456#64) 8 = u 1)
    (own : readLE m (u 2 + 40#64) 8 = s) (self : r 10 = s) (digit : r 5 = BitVec.ofNat 64 h)
    (value : Symbolic.Bytes m (u 2 + 18446744073709551575#64) y.bytes)
    (at_ : StoreAt m s d cap n roots) (fit : roots.length ≤ cap)
    (enough : 2 * G.fee * joins l roots +
      moveCost G cap (carry l roots y).length ≤ k)
    (result : ∀ q heap d' cap', Moved G start heap d cap (carry l roots y).length d' cap' →
      StoreAt heap s d' cap' (n + 1) (carry l roots y) → out q heap) :
    Leads G.p G.lib ⟨0x2ea86e#64, r, m⟩ (Returned G ⟨pc, u, start⟩ writes cost out) := by
  subst digits
  have stop {r : Nat → Word} {m : Memory} {k : Nat} {roots : List Hash256} {y : Hash256} {h : Nat}
      (few : h < 64) (filled : Filled (n / 2 ^ h) roots) (even : n / 2 ^ h % 2 = 0)
      (jumps : Linked G.p BtcdJumpsRV64.image m) (code : Linked G.p BtcdMerkleRV64.image m)
      (now : Now G S ⟨u 2, writes, cost, start⟩ (u 2 + 18446744073709551456#64) (G.deep + 104)
        (merkleAddRanges (u 2) s d cap) (merkleAddRanges (u 2) s d cap) [] k m)
      (top : r 2 = u 2 + 18446744073709551456#64) (thread : r 27 = G.thread)
      (back : readLE m (u 2 + 18446744073709551456#64) 8 = u 1)
      (own : readLE m (u 2 + 40#64) 8 = s) (self : r 10 = s) (digit : r 5 = BitVec.ofNat 64 h)
      (value : Symbolic.Bytes m (u 2 + 18446744073709551575#64) y.bytes)
      (at_ : StoreAt m s d cap n roots) (fit : roots.length ≤ cap)
      (enough : moveCost G cap (roots.length + 1) ≤ k)
      (result : ∀ q heap d' cap', Moved G start heap d cap (roots.length + 1) d' cap' →
        StoreAt heap s d' cap' (n + 1) (y :: roots) → out q heap) :
      Leads G.p G.lib ⟨0x2ea86e#64, r, m⟩ (Returned G ⟨pc, u, start⟩ writes cost out) := by
    have whole := room
    obtain ⟨frame, store, array, args, fa, sa, aa, small⟩ := room
    have leaves := at_.leaves
    have still := now.world.still
    have skirts := now.skirts
    have short : roots.length ≤ 63 := filled.few (lt_of_le_of_lt (Nat.div_le_self _ _) big)
    go_run
    rw [ite_eq_left ((digit_zero few big).mpr even)]
    exact leads_addAppend rt msg types whole jumps code now (by tx_fact) (by tx_fact) thread' link
      back own (by tx_fact) value at_ fit (by omega) enough result
  induction roots generalizing r m k y h with
  | nil =>
    refine stop few filled ?_ jumps code now top thread back own self digit value at_ fit
      (le_trans (Nat.le_add_left _ _) enough) result
    by_contra odd
    obtain ⟨_, _, no, _⟩ := filled.odd (by omega)
    cases no
  | cons z rest ih =>
    by_cases odd : n / 2 ^ h % 2 = 0
    · rw [carry, ite_eq_right (by omega)] at enough result
      exact stop few filled odd jumps code now top thread back own self digit value at_ fit
        (le_trans (Nat.le_add_left _ _) enough) result
    replace odd : n / 2 ^ h % 2 = 1 := by omega
    obtain ⟨_, _, eq, less⟩ := filled.odd odd
    obtain ⟨rfl, rfl⟩ := List.cons.inj eq
    rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ] at less
    rw [carry, joins, ite_eq_left odd, ite_eq_left odd, Nat.div_div_eq_div_mul, ← Nat.pow_succ]
      at enough
    rw [carry, ite_eq_left odd, Nat.div_div_eq_div_mul, ← Nat.pow_succ] at result
    have next : h + 1 < 64 := by
      by_contra! large
      obtain rfl : h = 63 := by omega
      rw [Nat.div_eq_of_lt big] at odd
      cases odd
    have whole := room
    obtain ⟨frame, store, array, args, fa, sa, aa, small⟩ := room
    obtain ⟨data, len, size, leaves, first, roots'⟩ := at_
    have still := now.world.still
    have skirts := now.skirts
    have flag := rt.flag
    go_run
    rw [ite_eq_right ((digit_zero few big).not.mpr (by omega))]
    go_run 270
    go_zero heap
    go_run
    rw [List.length_cons] at fit
    rw [List.length_cons, length_pred]
    have inside : ¬(BitVec.ofNat 64 cap).toNat < (BitVec.ofNat 64 rest.length).toNat := by
      simp only [BitVec.toNat_ofNat]
      omega
    rw [ite_eq_right inside]
    have part := slot_part (d := d) (i := rest.length) fit (by omega)
    have place := slot_owned array (i := rest.length) fit
    have free : Away (d + BitVec.ofNat 64 (32 * rest.length), 32)
        [(u 2 + 18446744073709551456#64, 160), (s, 32), (u 2 + 8#64, 40)] :=
      away_cons (apart_parts' (fa _ (.tail _ (.head _))) part .refl)
        (away_cons (apart_parts' (sa _ (.head _)) part .refl)
          (away_cons (apart_parts (aa _ (.head _)) part .refl) away_nil))
    go_run 340
    rw [slot_shift]
    generalize d + BitVec.ofNat 64 (32 * rest.length) = e at first part place free ⊢
    go_run 344
    go_copy heap
    replace first := (first.same (heap := _) z.length_val (by region)).copy z.length_val.le copy
    go_run
    go_meet 0x2ea804 [9, 10] with v heap
    unfold merkleAddRanges at now
    go_run
    replace value := value.same (heap := Btcd.RiscV.storeLE 8 heap s d) y.length_val (by region)
    replace first := first.same (heap := Btcd.RiscV.storeLE 8 heap s d) z.length_val (by region)
    replace roots' := roots'.same (heap := Btcd.RiscV.storeLE 8 heap s d) (n := 32 * cap)
      (by omega) (by omega) (by region)
    rw [Nat.mul_succ, Nat.add_right_comm] at enough
    have cheap : 2 * G.fee ≤ k := le_trans (Nat.le_add_left _ _) enough
    replace enough := Nat.le_sub_of_add_le enough
    go_call leads_merkleBranches rt msg jumps code types' with q heap hash
    go_run 150
    go_copy heap
    replace hash := hash.copy (Merkle.combine z y).length_val.le copy
    go_run 230
    refine ih (h := h + 1) (filled := less) next jumps code (k := k - 2 * G.fee) (by go_state)
      (by tx_fact) (by tx_fact) (by tx_fact) (by tx_fact) (by tx_fact) ?_ hash
      ⟨by tx_fact, by tx_fact, by tx_fact, by tx_fact, ?_⟩ (by omega) enough result
    · simp only [↓readPut, BitVec.setWidth_ofNat_of_le (by decide : 8 ≤ 64)]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      omega
    · exact roots'.same (n := 32 * cap) (by omega) (by omega) (by region)

set_option maxRecDepth 65536 in
/-- The method `add` gets the store in X10 and the new hash on the stack. -/
theorem leads_merkleAdd {r : Nat → Word} (rt : Runtime G) (msg : MessageLibrary G)
    (types : BtcdTypes S) (types' : MerkleTypes S)
    (jumps : Linked G.p BtcdJumpsRV64.image m) (code : Linked G.p BtcdMerkleRV64.image m)
    (ready : Ready G S r m [(r 10, 32), (d, 32 * cap), (r 2 + 8#64, 40)] [] (G.deep + 264) k)
    (store : Owned G.p.readable G.p.writable 8 (r 10, 32))
    (array : Owned G.p.readable G.p.writable 8 (d, 32 * cap))
    (args : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 40))
    (apart : [(r 10, 32), (d, 32 * cap), (r 2 + 8#64, 40)].Pairwise Apart) (small : cap ≤ 1000)
    (value : Symbolic.Bytes m (r 2 + 8#64) y.bytes) (at_ : StoreAt m (r 10) d cap n roots)
    (fit : roots.length ≤ cap) (big : n < 2 ^ 63) (filled : Filled n roots)
    (enough : 2 * G.fee * joins n roots + moveCost G cap (carry n roots y).length ≤ k) :
    Leads G.p G.lib ⟨btcdRV64MerkleAddBase, r, m⟩ (Returned G ⟨btcdRV64MerkleAddBase, r, m⟩
      [(r 10, 32), (d, 32 * cap), (r 2 + 8#64, 40)] k fun _ heap => ∃ d' cap',
        Moved G m heap d cap (carry n roots y).length d' cap' ∧
          StoreAt heap (r 10) d' cap' (n + 1) (carry n roots y)) := by
  obtain ⟨data, len, size, leaves, roots'⟩ := at_
  go_start 160
  go_run 46
  go_copy heap
  replace value := (value.same (heap := _) y.length_val (by region)).copy y.length_val.le copy
  go_run 230
  have room : AddRoom G (r 2) (r 10) d cap :=
    ⟨frame, store, array, args, away, by region, by region, small⟩
  refine leads_addLoop (h := 0) (k := k) rt msg types types' room roots thread link big (by decide)
    (by rw [pow_zero, Nat.div_one]) filled jumps code (by go_state) (by tx_fact) (by tx_fact)
    (by tx_fact) (by tx_fact) (by tx_fact) (by tx_fact) value
    ⟨by tx_fact, by tx_fact, by tx_fact, by tx_fact, ?_⟩ fit enough
    fun q heap d' cap' moved store => ⟨d', cap', moved, store⟩
  exact roots'.same (n := 32 * cap) (by omega) (by omega) (by region)

end BtcLean.Impl.ISA.RV64.Chain
