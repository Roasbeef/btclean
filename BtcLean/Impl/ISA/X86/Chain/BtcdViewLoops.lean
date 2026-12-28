import BtcLean.Impl.ISA.RV64.Chain.Go.Slots
import BtcLean.Impl.ISA.X86.Chain.BtcdViewRead
import BtcLean.Impl.ISA.X86.Chain.Go.Midway

/-!
  # The two loops of btcd that update the view of the block chain on x86-64

  setTip first clears the new elements of the array. Then it walks from the new
  tip along the parents and stores each node at its height. It stops at the
  first node that the array already has.

  Checked claims:
  * `leads_viewClear`: the new elements are nil.
  * `leads_viewWalk`: if the array had the nodes of some chain, then it now has
    those of the new chain.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go
  (ChainAt Given Now Slots back back_next count_shift word_owned word_part)
open BtcLean.Impl.ISA.RV64.Chain (height_signed)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory} {l : List BlockHeader}
  {post : State → Prop} {t p p₀ : Word} {cap cap₀ c k : Nat} {n : List (Word × Nat)} {fs : Word}

set_option maxRecDepth 65536 in
/-- The loop stores the nodes from the tip down to the first one that the array
already has. The first `i` of them are in place. -/
theorem leads_viewWalk (rt : Runtime G) {f : Nat → Word} {i : Nat} {q : Nat → Word} {g : Flags}
    {heap : Memory} (code : Linked G.p BtcdViewAMD64.image heap)
    (ready : Ready G S r m [(r 4 + 8#64, 16), (r 0 + 8#64, 24), (p₀, 8 * cap₀)] []
      (G.deep + 80) c)
    (mid : Midway G 72 r m q heap)
    (now : Now G.base S ⟨r 4, [(r 4 + 8#64, 16), (r 0 + 8#64, 24), (p₀, 8 * cap₀)], c, m⟩
      (r 4 + 18446744073709551536#64) G.deep
      [(p, 8 * cap), (r 4 + 18446744073709551536#64, 80), (r 0 + 8#64, 24)]
      [(p, 8 * cap), (r 4 + 18446744073709551536#64, 80), (r 0 + 8#64, 24), (r 4, 8)] n k heap)
    (view : Owned (reads G.p) (writes G.p) 8 (r 0 + 8#64, 24))
    (array : Owned (reads G.p) (writes G.p) 8 (p, 8 * cap))
    (apart : Apart (p, 8 * cap) (r 4 + 18446744073709551536#64, 80))
    (apart' : Apart (p, 8 * cap) (r 0 + 8#64, 24)) (apart₂ : Apart (p, 8 * cap) (r 4, 8))
    (fits : l.length ≤ cap) (chain : ChainAt G.base S t l) (le : i ≤ l.length)
    (at_ : q 6 = r 0) (node : q 3 = back S t i)
    (data : readLE heap (r 0 + 8#64) 8 = p)
    (size : readLE heap (r 0 + 16#64) 8 = BitVec.ofNat 64 l.length)
    (slots : Slots heap p l.length fun k =>
      if l.length ≤ i + k then back S t (l.length - 1 - k) else f k)
    (old : ∀ j < l.length, f j ≠ 0#64 → f j = back S t (l.length - 1 - j) →
      ∀ k ≤ j, f k = back S t (l.length - 1 - k))
    (next : ∀ q g heap', Midway G 72 r m q heap' →
      Now G.base S ⟨r 4, [(r 4 + 8#64, 16), (r 0 + 8#64, 24), (p₀, 8 * cap₀)], c, m⟩
        (r 4 + 18446744073709551536#64) G.deep
        [(p, 8 * cap), (r 4 + 18446744073709551536#64, 80), (r 0 + 8#64, 24)]
        [(p, 8 * cap), (r 4 + 18446744073709551536#64, 80), (r 0 + 8#64, 24), (r 4, 8)] n k heap' →
      Slots heap' p l.length (fun k => back S t (l.length - 1 - k)) →
      Same (r 0 + 8#64, 24) heap heap' → Linked G.p BtcdViewAMD64.image heap' →
      Leads G.p G.lib ⟨0x7b49ae#64, q, g, heap', fs⟩ post) :
    Leads G.p G.lib ⟨0x7b4973#64, q, g, heap, fs⟩ post := by
  have flag := rt.flag
  induction rest : l.length - i generalizing i q g heap with
  | zero =>
    obtain rfl : i = l.length := by omega
    have none := chain.drop (k := l.length) le_rfl
    rw [List.drop_length] at none
    xgo_resume 72
    have kept := back
    clear back
    xgo_run
    rw [ite_eq_left (show back S t l.length = 0#64 from none)]
    exact next q _ heap mid now (slots.of fun k lt => by rw [ite_eq_left (by omega)])
      same_refl code
  | succ k' ih =>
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
    have shown₁ : Shown (reads G.p) _ _ := there.1.shown
    have height := there.1.height
    rw [show tail.length = l.length - 1 - i by omega] at height
    have lt : l.length - 1 - i < l.length := by omega
    have slot := word_part p (k := l.length - 1 - i) (n := cap) (by omega)
    xgo_resume 72
    have kept := back
    clear back
    xgo_run
    rw [ite_eq_right there.1.some]
    generalize index : l.length - 1 - i = j at *
    have there' := slots j lt
    dsimp only at there'
    rw [ite_eq_right (by omega)] at there'
    have own₂ := word_owned array (i := j) (by omega)
    xgo_run 256
    rw [height_signed (by omega)]
    xgo_run
    rw [ite_eq_right (by rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega)]
    rw [← count_shift] at there' own₂ slot
    xgo_run
    refine leads_branch (fun same => ?_) fun other => ?_
    · refine next _ _ heap ?_ now (slots.of fun k lt => ?_) same_refl code
      · xgo_midway
      · split_ifs with above
        · rfl
        · refine old j (by omega) ?_ ?_ k (by omega)
          · rw [same]
            exact there.1.some
          · rw [same]
            congr 1
            omega
    xgo_run
    xgo_meet 0x7b496c [0, 1, 3, 6] with u heap₁
    replace slots : Slots heap₁ p l.length _ := slots.same fun x hit =>
      (show Same (p, 8 * cap) heap heap₁ by region) x (lt_of_lt_of_le hit (by dsimp only; omega))
    xgo_run 243
    have two : Same (r 0 + 8#64, 24) heap (Btcd.RiscV.storeLE 8 heap₁
      (p + BitVec.ofNat 64 j <<< 3) (back S t i)) := by region
    refine ih (i := i + 1) code ?_ ?_ (by omega) ?_ ?_ ?_ ?_ ?_
      (fun q g heap' mid now slots two' code => next q g heap' mid now slots
        (fun x hit => (two' x hit).trans (two x hit)) code) (by omega)
    · xgo_midway
    · exact now.stores (by region)
    · simp only [↓readPut]
    · simp only [↓readPut]
      exact back_next t i
    · exact (two.read (by region)).trans data
    · exact (two.read (by region)).trans size
    · rw [count_shift]
      refine (slots.put lt (by omega) _).of fun k low => ?_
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
theorem leads_viewClear (rt : Runtime G) {f : Nat → Word} {i a : Nat} {q : Nat → Word}
    {g : Flags} {heap : Memory} (code : Linked G.p BtcdViewAMD64.image heap)
    (ready : Ready G S r m [(r 4 + 8#64, 16), (r 0 + 8#64, 24), (p₀, 8 * cap₀)] []
      (G.deep + 80) c)
    (mid : Midway G 72 r m q heap)
    (now : Now G.base S ⟨r 4, [(r 4 + 8#64, 16), (r 0 + 8#64, 24), (p₀, 8 * cap₀)], c, m⟩
      (r 4 + 18446744073709551536#64) G.deep
      [(p, 8 * cap), (r 4 + 18446744073709551536#64, 80), (r 4 + 8#64, 16), (r 0 + 8#64, 24)]
      [(p, 8 * cap), (r 4 + 18446744073709551536#64, 80), (r 4 + 8#64, 16), (r 0 + 8#64, 24),
        (r 4, 8)] n k
      heap)
    (view : Owned (reads G.p) (writes G.p) 8 (r 0 + 8#64, 24))
    (array : Owned (reads G.p) (writes G.p) 8 (p, 8 * cap))
    (apart : Apart (p, 8 * cap) (r 4 + 18446744073709551536#64, 80))
    (apart' : Apart (p, 8 * cap) (r 0 + 8#64, 24)) (apart₂ : Apart (p, 8 * cap) (r 4, 8))
    (apart₃ : Apart (p, 8 * cap) (r 4 + 8#64, 16))
    (fits : a ≤ cap) (few : cap < 2 ^ 30) (le : i ≤ cap) (index : q 2 = BitVec.ofNat 64 i)
    (stop : q 6 = BitVec.ofNat 64 a) (at_ : q 0 = r 0)
    (data : readLE heap (r 0 + 8#64) 8 = p)
    (size : readLE heap (r 0 + 16#64) 8 = BitVec.ofNat 64 a)
    (slots : Slots heap p i f) (zero : ∀ k, i ≤ k → f k = 0#64)
    (next : ∀ q g heap', Midway G 72 r m q heap' → q 6 = r 0 →
      Now G.base S ⟨r 4, [(r 4 + 8#64, 16), (r 0 + 8#64, 24), (p₀, 8 * cap₀)], c, m⟩
        (r 4 + 18446744073709551536#64) G.deep
        [(p, 8 * cap), (r 4 + 18446744073709551536#64, 80), (r 4 + 8#64, 16), (r 0 + 8#64, 24)]
        [(p, 8 * cap), (r 4 + 18446744073709551536#64, 80), (r 4 + 8#64, 16), (r 0 + 8#64, 24),
          (r 4, 8)] n k
        heap' →
      Slots heap' p a f → Same (r 4 + 8#64, 16) heap heap' →
      Same (r 0 + 8#64, 24) heap heap' → Linked G.p BtcdViewAMD64.image heap' →
      Leads G.p G.lib ⟨0x7b4965#64, q, g, heap', fs⟩ post) :
    Leads G.p G.lib ⟨0x7b49c3#64, q, g, heap, fs⟩ post := by
  have flag := rt.flag
  induction rest : a - i generalizing i q g heap with
  | zero =>
    xgo_resume 72
    xgo_run
    simp only [narrow_ofNat]
    rw [toInt_small32 (by omega), toInt_small32 (by omega), ite_eq_left (by omega)]
    xgo_run 229
    refine next _ _ heap ?_ ?_ now (slots.less (by omega)) same_refl same_refl code
    · xgo_midway
    · simp only [↓readPut]
  | succ k' ih =>
    have lt : i < a := by omega
    have own₁ := word_owned array (i := i) (by omega)
    have slot := word_part p (k := i) (n := cap) (by omega)
    rw [← count_shift] at own₁ slot
    xgo_resume 72
    xgo_run
    simp only [narrow_ofNat]
    rw [toInt_small32 (by omega), toInt_small32 (by omega), ite_eq_right (by omega)]
    xgo_run 334
    rw [height_signed (by omega)]
    xgo_run
    rw [ite_eq_right (by rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega)]
    xgo_run
    xgo_meet 0x7b49b9 [0, 1, 2, 6, 7] with u heap₁
    replace slots : Slots heap₁ p i f := slots.same fun x hit =>
      (show Same (p, 8 * cap) heap heap₁ by region) x (lt_of_lt_of_le hit (by dsimp only; omega))
    xgo_run 323
    have three : Same (r 4 + 8#64, 16) heap (Btcd.RiscV.storeLE 8 heap₁
      (p + BitVec.ofNat 64 i <<< 3) 0#64) := by region
    have two : Same (r 0 + 8#64, 24) heap (Btcd.RiscV.storeLE 8 heap₁
      (p + BitVec.ofNat 64 i <<< 3) 0#64) := by region
    replace slots := slots.push (by omega)
    rw [zero i le_rfl, ← count_shift] at slots
    refine ih (i := i + 1) code ?_ ?_ (by omega) ?_ ?_ ?_ ?_ ?_ slots
      (fun k low => zero k (by omega))
      (fun q g heap' mid at_ now slots three' two' code => next q g heap' mid at_ now slots
        (fun x hit => (three' x hit).trans (three x hit))
        (fun x hit => (two' x hit).trans (two x hit)) code) (by omega)
    · xgo_midway
    · exact now.stores (by region)
    · simp only [↓readPut]
      rw [narrow_ofNat, ← BitVec.ofNat_add, wide_small (by omega)]
    · simp only [↓readPut]
    · simp only [↓readPut]
    · exact (two.read (by region)).trans data
    · exact (two.read (by region)).trans size

end BtcLean.Impl.ISA.X86.Chain
