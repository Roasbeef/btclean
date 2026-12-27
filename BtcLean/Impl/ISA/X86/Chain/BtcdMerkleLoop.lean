import BtcLean.Impl.ISA.BlockRules.Forest
import BtcLean.Impl.ISA.X86.Chain.BtcdMerkleAdd

/-!
  # Adding a hash to the merkle store of btcd on x86-64

  The method `add` looks at the binary digits of the number of leaves. Each
  digit one stands for the root of a full tree. The method joins the new hash
  with these roots until it finds a digit zero.

  Checked claims:
  * `leads_merkleAdd`: the store gets the roots that `carry` computes. By
    `carry_forest` they are the roots of the list with one more hash.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Given Now Fresh)
open BtcLean.Impl.ISA.RV64.Chain (Roots StoreAt slot_part slot_owned slot_shift length_pred)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {u r : Nat → Word} {start m : Memory} {s d : Word}
  {cap n k cost : Nat} {roots : List Hash256} {y : Hash256} {writes_ new : List (Word × Nat)}
  {pc fs : Word} {f g : Flags} {out : (Nat → Word) → Memory → Prop}

/-- The code looks at one binary digit. -/
theorem digit_zero {h : Nat} (few : h < 64) (big : n < 2 ^ 63) :
    (BitVec.setWidth 32 (BitVec.ofNat 64 n >>> ((BitVec.ofNat 64 h).toNat % 64) &&&
        0#64 - if (BitVec.setWidth 8 (BitVec.ofNat 64 h)).toNat < 64 then 1#64 else 0#64)).getLsbD
      0 = false ↔ n / 2 ^ h % 2 = 0 := by
  have low : (BitVec.ofNat 64 h).toNat % 64 = h := by
    rw [BitVec.toNat_ofNat]
    omega
  have low' : (BitVec.setWidth 8 (BitVec.ofNat 64 h)).toNat = h := by
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  rw [low, low', ite_eq_left few, show 0#64 - 1#64 = BitVec.allOnes 64 from rfl, BitVec.and_allOnes,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ofNat]
  have lt : h < 64 := few
  simp only [Nat.zero_lt_succ, decide_true, Bool.true_and, Nat.add_zero, lt,
    Nat.testBit_eq_decide_div_mod_eq]
  simp

set_option maxRecDepth 65536 in
/-- The loop joins the new hash with the last roots. The method was entered with
`n` leaves. The loop has looked at `h` binary digits of this number. -/
theorem leads_addLoop (rt : Runtime G) (msg : MessageLibrary G) (types : BtcdTypes S)
    (types' : MerkleTypes S) (room : AddRoom G u start s d cap) (roots : List Hash256)
    (big : n < 2 ^ 63) {h l : Nat} (few : h < 64) (digits : l = n / 2 ^ h) (filled : Filled l roots)
    (st : AddState G S u start writes_ [] cost k s d cap r m)
    (own : readLE m (u 4 + 40#64) 8 = s) (self : r 0 = s) (digit : r 1 = BitVec.ofNat 64 h)
    (from_ : r 3 = u 4 + 18446744073709551575#64)
    (value : Symbolic.Bytes m (u 4 + 18446744073709551575#64) y.bytes)
    (at_ : StoreAt m s d cap n roots) (fit : roots.length ≤ cap)
    (enough : 2 * G.fee * joins l roots + moveCost G cap (carry l roots y).length ≤ k)
    (result : ∀ q heap d' cap', Moved G start heap d cap (carry l roots y).length d' cap' →
      StoreAt heap s d' cap' (n + 1) (carry l roots y) → out q heap) :
    Leads G.p G.lib ⟨0x7b6a7e#64, r, f, m, fs⟩
      (Returned G ⟨pc, u, g, start, fs⟩ writes_ cost out) := by
  subst digits
  have stop {r : Nat → Word} {f : Flags} {m : Memory} {k : Nat} {roots : List Hash256}
      {y : Hash256} {h : Nat}
      (few : h < 64) (filled : Filled (n / 2 ^ h) roots) (even : n / 2 ^ h % 2 = 0)
      (st : AddState G S u start writes_ [] cost k s d cap r m)
      (own : readLE m (u 4 + 40#64) 8 = s) (self : r 0 = s) (digit : r 1 = BitVec.ofNat 64 h)
      (from_ : r 3 = u 4 + 18446744073709551575#64)
      (value : Symbolic.Bytes m (u 4 + 18446744073709551575#64) y.bytes)
      (at_ : StoreAt m s d cap n roots) (fit : roots.length ≤ cap)
      (enough : moveCost G cap (roots.length + 1) ≤ k)
      (result : ∀ q heap d' cap', Moved G start heap d cap (roots.length + 1) d' cap' →
        StoreAt heap s d' cap' (n + 1) (y :: roots) → out q heap) :
      Leads G.p G.lib ⟨0x7b6a7e#64, r, f, m, fs⟩
        (Returned G ⟨pc, u, g, start, fs⟩ writes_ cost out) := by
    have whole := room
    add_resume room st
    have leaves := at_.leaves
    have short : roots.length ≤ 63 := filled.few (lt_of_le_of_lt (Nat.div_le_self _ _) big)
    xgo_run
    rw [ite_eq_left ((digit_zero few big).mpr even)]
    exact leads_addAppend rt msg types whole (by add_state) own (by xtx_fact) (by xtx_fact) value at_
      fit (by omega) enough result
  induction roots generalizing r f m k y h with
  | nil =>
    refine stop few filled ?_ st own self digit from_ value at_ fit
      (le_trans (Nat.le_add_left _ _) enough) result
    by_contra odd
    obtain ⟨_, _, no, _⟩ := filled.odd (by omega)
    cases no
  | cons z rest ih =>
    by_cases odd : n / 2 ^ h % 2 = 0
    · rw [carry, ite_eq_right (by omega)] at enough result
      exact stop few filled odd st own self digit from_ value at_ fit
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
    add_resume room st
    obtain ⟨data, len, size, leaves, first, roots'⟩ := at_
    have flag := rt.flag
    xgo_run
    rw [ite_eq_right ((digit_zero few big).not.mpr (by omega))]
    rw [List.length_cons] at fit
    xgo_run
    rw [List.length_cons, length_pred]
    have inside : ¬(BitVec.ofNat 64 cap).toNat < (BitVec.ofNat 64 rest.length).toNat := by
      simp only [BitVec.toNat_ofNat]
      omega
    rw [ite_eq_right inside]
    have part := slot_part (d := d) (i := rest.length) fit (by omega)
    have place := slot_owned array (i := rest.length) fit
    have free : Away (d + BitVec.ofNat 64 (32 * rest.length), 32)
        [(u 4 + 18446744073709551464#64, 152), (s, 32), (u 4 + 8#64, 40), (u 4, 8)] :=
      away_cons (apart_parts' (fa _ (.tail _ (.head _))) part .refl)
        (away_cons (apart_parts' (sa _ (.head _)) part .refl)
          (away_cons (apart_parts (aa _ (.head _)) part .refl)
            (away_cons (apart_parts (aa _ (.tail _ (.head _))) part .refl) away_nil)))
    xgo_run 202
    rw [slot_shift]
    generalize d + BitVec.ofNat 64 (32 * rest.length) = e at first part place free ⊢
    xgo_run
    refine leads_have (fun heap => Symbolic.Bytes heap (u 4 + 18446744073709551543#64) z.bytes ∧
      Symbolic.Bytes heap (u 4 + 18446744073709551575#64) y.bytes ∧ Roots heap d rest)
      ⟨by xgo_hash first with z.length_val, value.same y.length_val (by region),
        roots'.same (n := 32 * cap) (by omega) (by omega) (by region)⟩
      fun ⟨first, value, roots'⟩ => ?_
    xgo_meet 0x7b6a45 [0, 2, 3, 9] with v heap
    replace first := first.same (heap := heap) z.length_val (by region)
    replace value := value.same (heap := heap) y.length_val (by region)
    replace roots' := roots'.same (heap := heap) (n := 32 * cap) (by omega) (by omega) (by region)
    xgo_run
    refine leads_have (fun heap => Symbolic.Bytes heap (u 4 + 18446744073709551543#64) z.bytes ∧
      Symbolic.Bytes heap (u 4 + 18446744073709551575#64) y.bytes ∧ Roots heap d rest)
      ⟨first.same z.length_val (by region), value.same y.length_val (by region),
        roots'.same (n := 32 * cap) (by omega) (by omega) (by region)⟩
      fun ⟨first, value, roots'⟩ => ?_
    rw [Nat.mul_succ, Nat.add_right_comm] at enough
    have cheap : 2 * G.fee ≤ k := le_trans (Nat.le_add_left _ _) enough
    replace enough := Nat.le_sub_of_add_le enough
    xgo_call leads_merkleBranches rt msg code types' with q heap hash
    xgo_run 126
    refine ih (h := h + 1) (filled := less) next (k := k - 2 * G.fee) (y := Merkle.combine z y)
      (by add_state) (by xtx_fact) (by xtx_fact) ?_ (by xtx_fact) ?_
      ⟨by xtx_fact, by xtx_fact, by xtx_fact, by xtx_fact, ?_⟩ (by omega) enough result
    · simp only [↓readPut, readMemory]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      omega
    · xgo_hash hash with (Merkle.combine z y).length_val
    · exact roots'.same (n := 32 * cap) (by omega) (by omega) (by region)

set_option maxRecDepth 65536 in
/-- The method `add` gets the store in RAX and the new hash on the stack. -/
theorem leads_merkleAdd {r : Nat → Word} (rt : Runtime G) (msg : MessageLibrary G)
    (types : BtcdTypes S) (types' : MerkleTypes S)
    (code : Linked G.p BtcdMerkleAMD64.image m)
    (ready : Ready G S r m [(r 0, 32), (d, 32 * cap), (r 4 + 8#64, 40)] [] (G.deep + 264) k)
    (store : Owned (reads G.p) (writes G.p) 8 (r 0, 32))
    (array : Owned (reads G.p) (writes G.p) 8 (d, 32 * cap))
    (args : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 40))
    (apart : [(r 0, 32), (d, 32 * cap), (r 4 + 8#64, 40)].Pairwise Apart) (small : cap ≤ 1000)
    (value : Symbolic.Bytes m (r 4 + 8#64) y.bytes) (at_ : StoreAt m (r 0) d cap n roots)
    (fit : roots.length ≤ cap) (big : n < 2 ^ 63) (filled : Filled n roots)
    (enough : 2 * G.fee * joins n roots + moveCost G cap (carry n roots y).length ≤ k) :
    Leads G.p G.lib ⟨btcdAMD64MerkleAddBase, r, f, m, fs⟩
      (Returned G ⟨btcdAMD64MerkleAddBase, r, f, m, fs⟩
        [(r 0, 32), (d, 32 * cap), (r 4 + 8#64, 40)] k fun _ heap => ∃ d' cap',
          Moved G m heap d cap (carry n roots y).length d' cap' ∧
            StoreAt heap (r 0) d' cap' (n + 1) (carry n roots y)) := by
  obtain ⟨data, len, size, leaves, roots'⟩ := at_
  xgo_start 144
  xgo_run 126
  have room : AddRoom G r m (r 0) d cap :=
    ⟨frame, below, top, link, thread, ⟨low_zero, high_zero⟩, store, array, args, by region,
      by region, by region, small⟩
  refine leads_addLoop (S := S) (h := 0) (k := k) (y := y) rt msg types types' room roots big
    (by decide) (by rw [pow_zero, Nat.div_one]) filled (by add_state) (by xtx_fact) (by xtx_fact)
    (by xtx_fact) (by xtx_fact) (by xgo_hash value with y.length_val)
    ⟨by xtx_fact, by xtx_fact, by xtx_fact, by xtx_fact, ?_⟩ fit enough
    fun q heap d' cap' moved store => ⟨d', cap', moved, store⟩
  exact roots'.same (n := 32 * cap) (by omega) (by omega) (by region)

end BtcLean.Impl.ISA.X86.Chain
