import BtcLean.Impl.ISA.BlockImages.BtcdJumpsRV64
import BtcLean.Impl.ISA.RV64.Chain.BtcdViewRead
import BtcLean.Impl.ISA.RV64.Chain.Go.Slots

/-!
  # The two loops of btcd that update the view of the block chain on RV64

  setTip first clears the new elements of the array. Then it walks from the new
  tip along the parents and stores each node at its height. It stops at the
  first node that the array already has.

  Checked claims:
  * `leads_viewClear`: the new elements are nil.
  * `leads_viewWalk`: if the array had the nodes of some chain, then it now has
    those of the new chain.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {S : Given} {A : Activation} {r : Nat → Word} {m : Memory}
  {l : List BlockHeader} {post : State → Prop} {t v p sp : Word} {cap d : Nat}
  {n : List (Word × Nat)}

set_option maxRecDepth 65536 in
/-- The loop stores the nodes from the tip down to the first one that the array
already has. The first `i` of them are in place. -/
theorem leads_viewWalk (rt : Runtime G) {f : Nat → Word} {i : Nat}
    (jumps : Linked G.p BtcdJumpsRV64.image m) (code : Linked G.p BtcdViewRV64.image m)
    (now : Now G S A sp (G.deep + d) [(p, 8 * cap), (sp, 72), (v + 8#64, 24)]
      [(p, 8 * cap), (sp, 72), (v + 8#64, 24)] n 0 m)
    (_frame : Owned G.p.readable G.p.writable 8 (sp, 72))
    (view : Owned G.p.readable G.p.writable 8 (v + 8#64, 24))
    (array : Owned G.p.readable G.p.writable 8 (p, 8 * cap))
    (apart : Apart (p, 8 * cap) (sp, 72)) (apart' : Apart (p, 8 * cap) (v + 8#64, 24))
    (_apart₂ : Apart (sp, 72) (v + 8#64, 24)) (fits : l.length ≤ cap)
    (chain : ChainAt G S t l) (le : i ≤ l.length)
    (top : r 2 = sp) (thread : r 27 = G.thread) (at_ : r 6 = v) (node : r 11 = back S t i)
    (data : readLE m (v + 8#64) 8 = p) (size : readLE m (v + 16#64) 8 = BitVec.ofNat 64 l.length)
    (slots : Slots m p l.length fun k =>
      if l.length ≤ i + k then back S t (l.length - 1 - k) else f k)
    (old : ∀ j < l.length, f j ≠ 0#64 → f j = back S t (l.length - 1 - j) →
      ∀ k ≤ j, f k = back S t (l.length - 1 - k))
    (next : ∀ q heap, q 2 = sp → q 27 = G.thread →
      Now G S A sp (G.deep + d) [(p, 8 * cap), (sp, 72), (v + 8#64, 24)]
        [(p, 8 * cap), (sp, 72), (v + 8#64, 24)] n 0 heap →
      Slots heap p l.length (fun k => back S t (l.length - 1 - k)) →
      Same (sp, 72) m heap → Same (v + 8#64, 24) m heap → Linked G.p BtcdViewRV64.image heap →
      Leads G.p G.lib ⟨0x2e8c8a#64, q, heap⟩ post) :
    Leads G.p G.lib ⟨0x2e8c4a#64, r, m⟩ post := by
  have flag := rt.flag
  have still := now.world.still
  have skirts := now.skirts
  induction rest : l.length - i generalizing i r m with
  | zero =>
    obtain rfl : i = l.length := by omega
    have none := chain.drop (k := l.length) le_rfl
    rw [List.drop_length] at none
    go_run
    rw [ite_eq_left (show back S t l.length = 0#64 from none)]
    exact next r m top thread now (slots.of fun k lt => by rw [ite_eq_left (by omega)])
      same_refl same_refl code
  | succ k ih =>
    have low := chain.low
    have there := chain.drop (k := i) le
    have count : (l.drop i).length = l.length - i := List.length_drop
    obtain ⟨head, tail, eq⟩ : ∃ head tail, l.drop i = head :: tail := by
      cases h : l.drop i with
      | nil => rw [h, List.length_nil] at count; omega
      | cons head tail => exact ⟨head, tail, rfl⟩
    rw [eq] at there count
    rw [List.length_cons] at count
    have own₁ := there.1.own
    have shown₁ := there.1.shown
    have height := there.1.height
    rw [show tail.length = l.length - 1 - i by omega] at height
    have lt : l.length - 1 - i < l.length := by omega
    have slot := word_part p (k := l.length - 1 - i) (n := cap) (by omega)
    go_run
    rw [ite_eq_right there.1.some]
    go_run
    generalize index : l.length - 1 - i = j at *
    have there' := slots j lt
    dsimp only at there'
    rw [ite_eq_right (by omega)] at there'
    rw [height_signed (by omega), BitVec.toNat_ofNat, BitVec.toNat_ofNat, ite_eq_right (by omega)]
    have own₂ := word_owned array (i := j) (by omega)
    go_run 248
    rw [count_shift]
    go_run 250
    rw [BitVec.add_comm (BitVec.ofNat 64 _)]
    go_run
    refine leads_branch (fun same => ?_) fun other => ?_
    · refine next _ m ?_ ?_ now (slots.of fun k lt => ?_) same_refl same_refl code
      · simp only [↓readPut]
      · simp only [↓readPut]
      · split_ifs with above
        · rfl
        · refine old j (by omega) ?_ ?_ k (by omega)
          · rw [same]
            exact there.1.some
          · rw [same]
            congr 1
            omega
    go_run
    go_meet 0x2e8c44 [2, 5, 6, 11, 27] with u heap
    replace slots : Slots heap p l.length _ := slots.same fun x hit =>
      (show Same (p, 8 * cap) m heap by region) x (lt_of_lt_of_le hit (by dsimp only; omega))
    go_run 226
    have one : Same (sp, 72) m (Btcd.RiscV.storeLE 8 heap (p + BitVec.ofNat 64 (8 * j))
      (back S t i)) := by region
    have two : Same (v + 8#64, 24) m (Btcd.RiscV.storeLE 8 heap (p + BitVec.ofNat 64 (8 * j))
      (back S t i)) := by region
    replace now := now.stores (m' := Btcd.RiscV.storeLE 8 heap (p + BitVec.ofNat 64 (8 * j))
      (back S t i)) (by region)
    refine ih (i := i + 1) jumps code now (by omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_
      (fun q heap' top thread now slots one' two' code => next q heap' top thread now slots
        (fun x hit => (one' x hit).trans (one x hit)) (fun x hit => (two' x hit).trans (two x hit))
        code)
      now.world.still (by omega)
    · simp only [↓readPut]
    · simp only [↓readPut]
    · simp only [↓readPut]
    · simp only [↓readPut]
      exact back_next t i
    · exact (two.read (by region)).trans data
    · exact (two.read (by region)).trans size
    · refine (slots.put lt (by omega) _).of fun k low => ?_
      split_ifs with eq
      · rw [eq]
        congr 1
        omega
      · omega
      · rfl
      · omega
      · omega
      · rfl

set_option maxRecDepth 65536 in
/-- The loop clears the elements from the old length to the new one. -/
theorem leads_viewClear (rt : Runtime G) {f : Nat → Word} {i c : Nat} {e : Word}
    (jumps : Linked G.p BtcdJumpsRV64.image m) (code : Linked G.p BtcdViewRV64.image m)
    (now : Now G S A sp (G.deep + d) [(p, 8 * cap), (sp, 72), (e, 16), (v + 8#64, 24)]
      [(p, 8 * cap), (sp, 72), (e, 16), (v + 8#64, 24)] n 0 m)
    (_frame : Owned G.p.readable G.p.writable 8 (sp, 72))
    (view : Owned G.p.readable G.p.writable 8 (v + 8#64, 24))
    (array : Owned G.p.readable G.p.writable 8 (p, 8 * cap))
    (apart : Apart (p, 8 * cap) (sp, 72)) (apart' : Apart (p, 8 * cap) (v + 8#64, 24))
    (_apart₂ : Apart (sp, 72) (v + 8#64, 24)) (_spill : Owned G.p.readable G.p.writable 8 (e, 16))
    (apart₃ : Apart (p, 8 * cap) (e, 16)) (fits : c ≤ cap) (few : cap < 2 ^ 30)
    (le : i ≤ cap) (top : r 2 = sp) (thread : r 27 = G.thread) (index : r 6 = BitVec.ofNat 64 i)
    (stop : r 8 = BitVec.ofNat 64 c) (at_ : r 10 = v)
    (data : readLE m (v + 8#64) 8 = p) (size : readLE m (v + 16#64) 8 = BitVec.ofNat 64 c)
    (slots : Slots m p i f) (zero : ∀ k, i ≤ k → f k = 0#64)
    (next : ∀ q heap, q 2 = sp → q 27 = G.thread → q 6 = v →
      Now G S A sp (G.deep + d) [(p, 8 * cap), (sp, 72), (e, 16), (v + 8#64, 24)]
        [(p, 8 * cap), (sp, 72), (e, 16), (v + 8#64, 24)] n 0 heap →
      Slots heap p c f → Same (sp, 72) m heap → Same (e, 16) m heap →
      Same (v + 8#64, 24) m heap →
      Linked G.p BtcdJumpsRV64.image heap → Linked G.p BtcdViewRV64.image heap →
      Leads G.p G.lib ⟨0x2e8c3e#64, q, heap⟩ post) :
    Leads G.p G.lib ⟨0x2e8c9e#64, r, m⟩ post := by
  have flag := rt.flag
  have still := now.world.still
  have skirts := now.skirts
  induction rest : c - i generalizing i r m with
  | zero =>
    go_run
    rw [height_signed (by omega), toInt_small (by omega), toInt_small (by omega),
      ite_eq_left (by omega)]
    go_run 214
    refine next _ m ?_ ?_ ?_ now (slots.less (by omega)) same_refl same_refl same_refl jumps code
    all_goals simp only [↓readPut]
  | succ k ih =>
    have lt : i < c := by omega
    have own := word_owned array (i := i) (by omega)
    have slot := word_part p (k := i) (n := cap) (by omega)
    go_run
    rw [height_signed (by omega), toInt_small (by omega), toInt_small (by omega),
      ite_eq_right (by omega)]
    go_run
    rw [height_signed (by omega), BitVec.toNat_ofNat, BitVec.toNat_ofNat, ite_eq_right (by omega)]
    go_run 336
    rw [count_shift]
    go_run
    go_meet 0x2e8c98 [2, 5, 6, 8, 10, 27] with u heap
    replace slots : Slots heap p i f := slots.same fun x hit =>
      (show Same (p, 8 * cap) m heap by region) x (lt_of_lt_of_le hit (by dsimp only; omega))
    go_run 310
    have one : Same (sp, 72) m (Btcd.RiscV.storeLE 8 heap (p + BitVec.ofNat 64 (8 * i)) 0#64) := by
      region
    have three : Same (e, 16) m (Btcd.RiscV.storeLE 8 heap (p + BitVec.ofNat 64 (8 * i)) 0#64) := by
      region
    have two : Same (v + 8#64, 24) m
        (Btcd.RiscV.storeLE 8 heap (p + BitVec.ofNat 64 (8 * i)) 0#64) := by region
    replace now := now.stores (m' := Btcd.RiscV.storeLE 8 heap (p + BitVec.ofNat 64 (8 * i)) 0#64)
      (by region)
    replace slots := slots.push (by omega)
    rw [zero i le_rfl] at slots
    refine ih (i := i + 1) jumps code now (by omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ slots
      (fun k low => zero k (by omega))
      (fun q heap' top thread at_ now slots one' three' two' jumps code =>
        next q heap' top thread at_ now slots (fun x hit => (one' x hit).trans (one x hit))
          (fun x hit => (three' x hit).trans (three x hit))
          (fun x hit => (two' x hit).trans (two x hit)) jumps code)
      now.world.still (by omega)
    · simp only [↓readPut]
    · simp only [↓readPut]
    · simp only [↓readPut, BitVec.ofNat_add]
    · simp only [↓readPut]
    · simp only [↓readPut]
    · exact (two.read (by region)).trans data
    · exact (two.read (by region)).trans size

end BtcLean.Impl.ISA.RV64.Chain
