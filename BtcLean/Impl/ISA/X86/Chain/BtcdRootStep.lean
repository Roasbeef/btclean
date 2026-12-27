import BtcLean.Impl.ISA.X86.Chain.Go.SetCalls
import BtcLean.Impl.ISA.X86.Chain.RootState

/-!
  # The calls of btcd's merkle root on x86-64

  The method calcMerkleRoot asks each transaction for its id and adds the id to the
  store. This module proves these two calls for the state of the method.

  Checked claims:
  * `leads_rootAdd`: the call that adds a hash to the store.
  * `leads_rootAsk`: the call that asks a transaction for one of its ids.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Given Now Boxes Activation Caches boxCells)
open BtcLean.Impl.ISA.RV64.Chain (StoreAt Roots)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {c : RootCall} {d back : Word} {cap count e : Nat}
  {roots : List Hash256} {more : List (Word × Nat)} {m : Memory} {r : Nat → Word} {y : Hash256}
  {f : Flags} {fs : Word} {post : State → Prop}

/-- One more leaf. -/
theorem filled_carry (h : Filled count roots) : Filled (count + 1) (carry count roots y) := by
  obtain ⟨xs, len, rfl⟩ := h
  exact ⟨xs ++ [y], by simp [len], (carry_forest _ _ _ len).symm⟩

set_option maxRecDepth 65536 in
/-- The method adds a hash to the store. -/
theorem leads_rootAdd (fix : RootRoom G S c)
    (st : RootState G S c d cap count roots more (e + 2 * G.fee) m)
    (mid : Midway G 96 c.u c.start r m) (self_ : r 0 = c.s)
    (ret : readLE m (c.u 4 + 18446744073709551520#64) 8 = back) (canon : Canonical back)
    (value : Symbolic.Bytes m (c.u 4 + 18446744073709551528#64) y.bytes)
    (filled : Filled count roots) (big : count < 2 ^ 63)
    (next : ∀ d' cap' q g heap, Midway G 88 c.u c.start q heap →
      RootState G S c d' cap' (count + 1) (carry count roots y) more e heap →
      readLE heap (c.u 4 + 18446744073709551600#64) 8 =
        readLE m (c.u 4 + 18446744073709551600#64) 8 →
      Leads G.p G.lib ⟨back, q, g, heap, fs⟩ post) :
    Leads G.p G.lib ⟨btcdAMD64MerkleAddBase, r, f, m, fs⟩ post := by
  have size := carry_length count roots y
  have few : (carry count roots y).length ≤ 64 := (filled_carry filled).few (by omega)
  have pays : 2 * G.fee * joins count roots + moveCost G cap (carry count roots y).length ≤
      2 * G.fee * roots.length + moveRoom G cap + (e + 2 * G.fee) := by
    have : 2 * G.fee * joins count roots ≤ 2 * G.fee * roots.length + 2 * G.fee := by
      rw [← Nat.mul_succ]
      exact Nat.mul_le_mul_left _ (by omega)
    have : moveCost G cap (carry count roots y).length ≤ moveRoom G cap := by
      by_cases lt : cap < (carry count roots y).length
      · exact (Nat.le_add_left _ _).trans (moveRoom_pays few lt le_rfl)
      · rw [moveCost, ite_eq_right lt]
        exact Nat.zero_le _
    omega
  root_open fix st mid
  have arg : r 4 + 8#64 = c.u 4 + 18446744073709551528#64 := by
    rw [top_now]
    simp only [addLiterals, BitVec.add_assoc]
  have ready : Ready G S r m [(r 0, 32), (d, 32 * cap), (r 4 + 8#64, 40)] [] (G.deep + 264)
      (2 * G.fee * joins count roots + moveCost G cap (carry count roots y).length) := by
    rw [arg, self_]
    refine leads_ready now .refl ?_ below ?_ forward_now low_now high_now top_now thread_now ?_ ?_
      ?_ le_rfl pays ?_
    · rw [ret]
      exact canon
    · region
    · region
    · region
    · exact fun _ mem => nomatch mem
    · go_separate
  have call := leads_merkleAdd (f := f) (fs := fs) (d := d) (cap := cap) (roots := roots)
    (n := count) (y := y) fix.rt fix.msg fix.types fix.types' code ready
    (by rw [self_]; exact store) array (by rw [arg]; region) (by rw [arg, self_]; region) small
    (by rw [arg]; exact value) (by rw [self_]; exact at_) fit big filled le_rfl
  refine leads_boxes now boxes call .refl (by region) top_now (by rw [arg, self_]; region)
    (by rw [arg, self_]; region) pays ?_
  rw [arg, self_, top_now, ret]
  clear now still
  intro q g heap top same forward was now still spares ⟨boxes', d', cap', moved, new⟩ frozen
  x_transport frozen
  have paid : 2 * G.fee * (carry count roots y).length + 2 * G.fee * joins count roots =
      2 * G.fee * roots.length + 2 * G.fee := by rw [← Nat.mul_add, size, Nat.mul_succ]
  rcases moved with ⟨rfl, rfl, fit⟩ | ⟨lt, fit, small, fresh, own⟩
  · refine next d' cap' q _ heap ?_ ⟨code, sizes, now.less (by region) (by region)
      (by region) le_rfl ?_, boxes', array, away, small, new, fit, by xtx_fact, by xtx_fact,
      by xtx_fact, by xtx_fact⟩ (by xtx_fact)
    · xgo_midway
    have free : moveCost G cap' (carry count roots y).length = 0 :=
      ite_eq_right (Nat.not_lt.mpr fit)
    omega
  · have paid' := moveRoom_pays (G := G) few lt fit
    have clear := was.away (l' := [(c.u 4 + 18446744073709551520#64, 96), (c.s, 32),
      (c.u 4 + 8#64, 72), (c.u 4, 8)]) fresh (by region) fun _ mem => nomatch mem
    have now := Now.grow was now fresh (by region)
    refine next d' cap' q _ heap (by xgo_midway) ⟨code, sizes, now.less (by region) (by region)
      (by region) le_rfl (by omega), (boxes.grow boxes' fresh).less (by region), own, clear,
      small, new, fit, by xtx_fact, by xtx_fact, by xtx_fact, by xtx_fact⟩ (by xtx_fact)

/-- The first eight bytes of a structure btcutil.Tx, its caches and the rest of it meet no
range that the caller can write. -/
theorem box_far {A : Activation} {sp b : Word} {depth k : Nat}
    {w l new : List (Word × Nat)} {t : Word × Nat} (now : Now G.base S A sp depth w l new k m)
    (mem : t ∈ w) (one : Within S.I (b, 8)) (two : Apart t (b + 8#64, 24))
    (three : Within S.I (b + 32#64, 32)) : Apart t (b, 64) := by
  intro x hit other
  have other : (x - b).toNat < 64 := other
  have input := (now.able t mem x hit).2.2
  by_cases low : (x - b).toNat < 8
  · exact input (one x low)
  by_cases mid : (x - b).toNat < 32
  · refine two x hit ?_
    change (x - (b + 8#64)).toNat < 24
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat] at *
    omega
  · refine input (three x ?_)
    change (x - (b + 32#64)).toNat < 32
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat] at *
    omega

set_option maxRecDepth 65536 in
/-- The method asks a transaction for one of its ids. -/
theorem leads_rootAsk {i : Nat} {tx : Tx} {h : Hash256} {pc : Word} (fix : RootRoom G S c)
    (st : RootState G S c d cap count roots more (e + idCost G tx) m)
    (mid : Midway G 96 c.u c.start r m)
    (ret : readLE m (c.u 4 + 18446744073709551520#64) 8 = back) (canon : Canonical back)
    (one : c.txs[i]? = some tx) (arg : r 0 = S.data (c.a + BitVec.ofNat 64 (8 * i)))
    (site : (pc = btcdAMD64TxHashBase ∧ h = tx.txid) ∨
      (pc = btcdAMD64TxWitnessHashBase ∧ h = tx.wtxid))
    (next : ∀ more' q g heap, Midway G 88 c.u c.start q heap →
      RootState G S c d cap count roots (more ++ more') e heap →
      Shown (reads G.p) 1 (q 0, 32) →
      Away (q 0, 32) (rootRanges (c.u 4) c.s d cap) → Symbolic.Bytes heap (q 0) h.bytes →
      readLE heap (c.u 4 + 18446744073709551600#64) 8 =
        readLE m (c.u 4 + 18446744073709551600#64) 8 →
      Leads G.p G.lib ⟨back, q, g, heap, fs⟩ post) :
    Leads G.p G.lib ⟨pc, r, f, m, fs⟩ post := by
  obtain ⟨lt, two⟩ := List.getElem?_eq_some_iff.mp one
  have box := (fix.items.at_ lt).2.2
  rw [two, ← arg] at box
  have at_b := fix.bs i lt
  rw [← arg] at at_b
  have short := fix.short tx (List.mem_of_getElem? one)
  have cells := fix.cells_away
  root_open fix st mid
  have mem : (r 0 + 8#64, 24) ∈ boxCells c.bs :=
    List.mem_map.mpr ⟨r 0, List.mem_of_getElem? at_b, rfl⟩
  have spill : r 4 + 8#64 = c.u 4 + 18446744073709551528#64 := by
    rw [top_now]
    simp only [addLiterals, BitVec.add_assoc]
  have far : Apart (r 4 + 8#64, 8) (r 0, 64) := by
    rw [spill]
    refine box_far (now.less (w' := [(c.u 4 + 18446744073709551528#64, 8)]) (l' := []) (n' := [])
      (by region) (by region) (by region) le_rfl le_rfl) (.head _) box.own ?_ box.own'
    exact fun x hit other => boxes.pool.away _ mem (c.u 4 + 18446744073709551520#64, 96) (.head _) x
      other ((by region : Part (c.u 4 + 18446744073709551528#64, 8)
        (c.u 4 + 18446744073709551520#64, 96)) x hit)
  have cheap : 2 * G.fee ≤ idCost G tx := by
    rw [idCost]
    omega
  have call (ready : Ready G S r m [(r 4 + 8#64, 8), (r 0 + 8#64, 24)] (c.hs ++ more)
      (G.deep + 248) (idCost G tx)) (caches : Caches G.base m (c.hs ++ more) (r 0) tx) :
      Leads G.p G.lib ⟨pc, r, f, m, fs⟩
        (Returned G ⟨pc, r, f, m, fs⟩ [(r 4 + 8#64, 8), (r 0 + 8#64, 24)] (idCost G tx)
          fun q heap => ∃ new, IdResult G m (c.hs ++ more) (r 0) tx h new q heap) := by
    rcases site with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact leads_txHash fix.rt fix.msg fix.types fix.types' code sizes ready
        (by rw [spill]; region) far box caches short.1
    · exact (leads_txWitnessHash fix.rt fix.msg fix.types code (ready.less
        (fun s mem => ⟨s, mem, .refl⟩) (fun s mem => ⟨s, List.mem_append_right _ mem, .refl⟩)
        ready.separate (by omega) cheap) (by rw [spill]; region) far box caches short.2).mono
          fun t back => back.widen ready (fun s mem => ⟨s, mem, .refl⟩) cheap fun q heap out _ _ =>
            out
  have start : c.u 4 + 18446744073709551520#64 + 8#64 = r 4 + 8#64 := by rw [top_now]
  refine leads_boxId (d := G.deep + 248) (cost := idCost G tx) now boxes cells at_b one
    (by rw [start]; exact call) .refl (by region) (by rw [ret]; exact canon) below (by region)
    (by region) forward_now low_now high_now top_now thread_now (by omega) (by region) (by region)
    (by omega) ?_
  rw [top_now, ret]
  intro more'
  xgo_next q heap ⟨boxes, mem, shown, value⟩
  rw [List.append_assoc] at mem
  obtain ⟨data, size, room, leaves, roots'⟩ := at_
  exact next _ q _ heap (by xgo_midway) ⟨code, sizes, now.less (by region) (by region)
    (by region) le_rfl (by omega), boxes, array, away, small,
    ⟨by xtx_fact, by xtx_fact, by xtx_fact, by xtx_fact, roots'.same (n := 32 * cap) (by omega)
      (by omega) (by region)⟩, fit, by xtx_fact, by xtx_fact, by xtx_fact, by xtx_fact⟩
    shown (boxes.away _ mem) value (by xtx_fact)

end BtcLean.Impl.ISA.X86.Chain
