import BtcLean.Impl.ISA.RV64.Chain.RootState

/-!
  # The calls of btcd's merkle root on RV64

  The method calcMerkleRoot asks each transaction for its id and adds the id to the
  store. This module proves these two calls for the state of the method.

  Checked claims:
  * `leads_rootAdd`: the call that adds a hash to the store.
  * `leads_rootAsk`: the call that asks a transaction for one of its ids.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go BlockRules

variable {G : Program} {S : Given} {c : RootCall} {d : Word} {cap count e : Nat}
  {roots : List Hash256} {more : List (Word × Nat)} {m : Memory} {r : Nat → Word} {y : Hash256}
  {post : State → Prop}

/-- One more leaf. -/
theorem Filled.carry (h : Filled count roots) : Filled (count + 1) (carry count roots y) := by
  obtain ⟨xs, len, rfl⟩ := h
  exact ⟨xs ++ [y], by simp [len], (carry_forest _ _ _ len).symm⟩

set_option maxRecDepth 65536 in
/-- The method adds a hash to the store. -/
theorem leads_rootAdd (fix : RootRoom G S c)
    (st : RootState G S c d cap count roots more (e + 2 * G.fee) m) (top : r 2 = c.sp)
    (thread : r 27 = G.thread) (link : (r 1).toNat % 2 = 0) (self : r 10 = c.s)
    (value : Symbolic.Bytes m (c.sp + 8#64) y.bytes) (filled : Filled count roots)
    (big : count < 2 ^ 63)
    (next : ∀ d' cap' q heap, q 2 = c.sp → q 27 = G.thread →
      RootState G S c d' cap' (count + 1) (carry count roots y) more e heap →
      readLE heap (c.sp + 80#64) 8 = readLE m (c.sp + 80#64) 8 →
      Leads G.p G.lib ⟨r 1, q, heap⟩ post) :
    Leads G.p G.lib ⟨btcdRV64MerkleAddBase, r, m⟩ post := by
  have size := carry_length count roots y
  have few : (carry count roots y).length ≤ 64 := (Filled.carry filled).few (by omega)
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
  obtain ⟨A, sp, back, s, a, witness, bs, txs, hs⟩ := c
  obtain ⟨rt, msg, types, types', frame, store, args, fa, sa, items, -, few', short⟩ := fix
  obtain ⟨jumps, code, sizes, now, boxes, array, away, small, at_, fit, link', self', list, len,
    flag⟩ := st
  dsimp only at *
  subst top self
  have still := now.world.still
  have skirts := now.skirts
  refine leads_boxes now boxes (leads_merkleAdd rt msg types types' jumps code (d := d) (cap := cap)
    (roots := roots) (n := count) (now.ready .refl link rfl thread (by region) (by region)
      (by region) le_rfl pays (by go_separate)) store array (by region) (by region) small value at_
    fit big filled le_rfl) .refl (by region) rfl thread (by region) (by region) pays ?_
  intro q heap top thread was now still spares ⟨boxes', d', cap', moved, new⟩ frozen
  rv_transport frozen
  have paid : 2 * G.fee * (carry count roots y).length + 2 * G.fee * joins count roots =
      2 * G.fee * roots.length + 2 * G.fee := by rw [← Nat.mul_add, size, Nat.mul_succ]
  rcases moved with ⟨rfl, rfl, fit⟩ | ⟨lt, fit, small, fresh, own⟩
  · refine next d' cap' q heap top thread ⟨jumps, code, sizes, now.less (by region) (by region)
      (by region) le_rfl ?_, boxes', array, away, small, new, fit, by tx_fact, by tx_fact,
      by tx_fact, by tx_fact, by tx_fact⟩ (by tx_fact)
    have free : moveCost G cap' (carry count roots y).length = 0 :=
      ite_eq_right (Nat.not_lt.mpr fit)
    omega
  · have paid' := moveRoom_pays (G := G) few lt fit
    have clear := was.away (l' := [(r 2, 88), (r 10, 32), (r 2 + 96#64, 72)]) fresh (by region)
      others_nil
    have now := Now.grow was now fresh (by region)
    refine next d' cap' q heap top thread ⟨jumps, code, sizes, now.less (by region) (by region)
      (by region) le_rfl (by omega), (boxes.grow boxes' fresh).less (by region), own, clear,
      small, new, fit, by tx_fact, by tx_fact, by tx_fact, by tx_fact, by tx_fact⟩ (by tx_fact)

/-- The first eight bytes of a structure btcutil.Tx, its caches and the rest of it meet no
range that the caller can write. -/
theorem box_apart {b : Word} {t : Word × Nat} (able : Able G S t) (one : Within S.I (b, 8))
    (two : Apart t (b + 8#64, 24)) (three : Within S.I (b + 32#64, 32)) : Apart t (b, 64) := by
  intro x hit other
  have other : (x - b).toNat < 64 := other
  have input := (able x hit).2.2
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

/-- The same for a range that the function writes. -/
theorem box_far {A : Activation} {sp b : Word} {depth k : Nat}
    {w l new : List (Word × Nat)} {t : Word × Nat} (now : Now G S A sp depth w l new k m)
    (mem : t ∈ w) (one : Within S.I (b, 8)) (two : Apart t (b + 8#64, 24))
    (three : Within S.I (b + 32#64, 32)) : Apart t (b, 64) :=
  box_apart (now.able t mem) one two three

set_option maxRecDepth 65536 in
/-- The method asks a transaction for one of its ids. -/
theorem leads_rootAsk {i : Nat} {tx : Tx} {h : Hash256} {pc : Word} (fix : RootRoom G S c)
    (st : RootState G S c d cap count roots more (e + idCost G tx) m) (top : r 2 = c.sp)
    (thread : r 27 = G.thread) (link : (r 1).toNat % 2 = 0) (one : c.txs[i]? = some tx)
    (arg : r 10 = S.data (c.a + BitVec.ofNat 64 (8 * i)))
    (site : (pc = btcdRV64TxHashBase ∧ h = tx.txid) ∨
      (pc = btcdRV64TxWitnessHashBase ∧ h = tx.wtxid))
    (next : ∀ more' q heap, q 2 = c.sp → q 27 = G.thread →
      RootState G S c d cap count roots (more ++ more') e heap →
      Shown G.p.readable 1 (q 10, 32) → Held G c.sp heap (q 10, 32) →
      Away (q 10, 32) [(c.sp, 88), (c.s, 32), (d, 32 * cap), (c.sp + 96#64, 72)] →
      Symbolic.Bytes heap (q 10) h.bytes →
      readLE heap (c.sp + 80#64) 8 = readLE m (c.sp + 80#64) 8 →
      Leads G.p G.lib ⟨r 1, q, heap⟩ post) :
    Leads G.p G.lib ⟨pc, r, m⟩ post := by
  obtain ⟨lt, two⟩ := List.getElem?_eq_some_iff.mp one
  have box := (fix.items.at_ lt).2.2
  rw [two, ← arg] at box
  have at_b := fix.bs i lt
  rw [← arg] at at_b
  have short := fix.short tx (List.mem_of_getElem? one)
  obtain ⟨A, sp, back, s, a, witness, bs, txs, hs⟩ := c
  obtain ⟨rt, msg, types, types', frame, store, args, fa, sa, -, -, few', -⟩ := fix
  obtain ⟨jumps, code, sizes, now, boxes, array, away, small, at_, fit, link', self', list, len,
    flag⟩ := st
  dsimp only at *
  subst top
  have mem : (r 10 + 8#64, 24) ∈ boxCells bs :=
    List.mem_map.mpr ⟨r 10, List.mem_of_getElem? at_b, rfl⟩
  have far : Apart (r 2 + 8#64, 8) (r 10, 64) := by
    refine box_far (now.less (w' := [(r 2 + 8#64, 8)]) (l' := []) (n' := []) (by region)
      (by region) (by region) le_rfl le_rfl) (.head _) box.own ?_ box.own'
    exact fun x hit other => boxes.pool.away _ mem (r 2, 88) (.head _) x other
      ((by region : Part (r 2 + 8#64, 8) (r 2, 88)) x hit)
  have cheap : 2 * G.fee ≤ idCost G tx := by
    rw [idCost]
    omega
  have call (ready : Ready G S r m [(r 2 + 8#64, 8), (r 10 + 8#64, 24)] (hs ++ more)
      (G.deep + 240) (idCost G tx)) (caches : Caches G m (hs ++ more) (r 10) tx) :
      Leads G.p G.lib ⟨pc, r, m⟩ (Returned G ⟨pc, r, m⟩ [(r 2 + 8#64, 8), (r 10 + 8#64, 24)]
        (idCost G tx) fun q heap => ∃ new, IdResult G m (hs ++ more) (r 10) tx h new q heap) := by
    rcases site with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact leads_txHash rt msg types types' jumps code sizes ready (by region) far box caches
        short.1
    · exact (leads_txWitnessHash rt msg types jumps code (ready.less (fun s mem => ⟨s, mem, .refl⟩)
        (fun s mem => ⟨s, List.mem_append_right _ mem, .refl⟩) ready.separate (by omega) cheap)
        (by region) far box caches short.2).mono fun t back =>
          back.widen ready (fun s mem => ⟨s, mem, .refl⟩) cheap fun q heap out _ _ => out
  have still := now.world.still
  have skirts := now.skirts
  refine leads_boxId now boxes at_b one call .refl (by region) link rfl thread (by omega)
    (by region) (by region) (by omega) ?_
  intro more' q heap top thread was now still spares ⟨boxes, mem, shown, value⟩ frozen
  rv_transport frozen
  rw [List.append_assoc] at mem
  obtain ⟨data, size, room, leaves, roots'⟩ := at_
  exact next more' q heap top thread ⟨jumps, code, sizes, now.less (by region) (by region)
    (by region) le_rfl (by omega), boxes, array, away, small, ⟨by tx_fact, by tx_fact, by tx_fact,
    by tx_fact, roots'.same (n := 32 * cap) (by omega) (by omega) (by region)⟩, fit,
    by tx_fact, by tx_fact, by tx_fact, by tx_fact, by tx_fact⟩ shown (boxes.held _ mem)
    (boxes.away _ mem) value (by tx_fact)

/-- Writes to the locals of the method keep the state. -/
theorem RootState.locals {heap : Memory} (fix : RootRoom G S c)
    (st : RootState G S c d cap count roots more e m) (jumps : Linked G.p BtcdJumpsRV64.image heap)
    (code : Linked G.p BtcdMerkleRV64.image heap) (sizes : Linked G.p BtcdSizesRV64.image heap)
    (changes : Changes [(c.sp + 8#64, 80)] m heap) :
    RootState G S c d cap count roots more e heap := by
  obtain ⟨-, -, -, -, frame, store, args, fa, sa, -, -, -, -⟩ := fix
  obtain ⟨-, -, -, now, boxes, array, away, small, ⟨data, size, room, leaves, roots'⟩, fit, link',
    self', list, len, flag⟩ := st
  have changes' : Changes [(c.sp, 88), (c.s, 32), (d, 32 * cap), (c.sp + 96#64, 72)] m heap := by
    region
  exact ⟨jumps, code, sizes, now.stores changes', boxes.stores now.able (by region) changes', array,
    away, small, ⟨by tx_fact, by tx_fact, by tx_fact, by tx_fact, roots'.same (n := 32 * cap)
    (by omega) (by omega) (by region)⟩, fit, by tx_fact, by tx_fact, by tx_fact, by tx_fact,
    by tx_fact⟩

end BtcLean.Impl.ISA.RV64.Chain
