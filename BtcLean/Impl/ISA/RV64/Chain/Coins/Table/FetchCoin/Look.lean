import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.FetchCoin.Opened

/-!
# The lookup of `FetchCoin`

The first part of the function saves its registers, computes the hash code of the outpoint and
calls `_M_find_before_node`.

Checked claims:

* `fetchLook`: the function reaches the test of the result. Only its stack has changed.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {B : CoinBase p H} {v w : Word}
  {coins under : UtxoSet} {s : CacheShape} {G : List (Word × Nat)} {o : OutPoint} {k : Nat}
  {cell : Word} {r u : Nat → Word} {m heap : Memory}

/-- The stack for the functions of the table is a part of the stack. -/
theorem FetchSite.nearPart (site : FetchSite p lib H B v coins s w under G o k cell r m) :
    Part (r 2 - 4448#64, 4448) (stackBelow (r 2) (k + 96)) :=
  below_head (a := r 2) (j := 4448) (n := k + 96) (by have := site.deep; omega)

/-- The stack for the functions of the table. -/
theorem FetchSite.near (site : FetchSite p lib H B v coins s w under G o k cell r m) :
    Owned p.readable p.writable 16 (r 2 - 4448#64, 4448) ∧ H.Owned m (r 2 - 4448#64) 4448 ∧
      ∀ f ∈ s.ranges v ++ G, Apart (r 2 - 4448#64, 4448) f := by
  have deep := site.deep
  have round := site.round
  have part := site.nearPart
  have own := below_owned site.stack (i := 0) (j := 4448) (by omega) (by omega)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.sub_zero] at own
  exact ⟨own, taken_part site.stackTaken part, fun f mem => ((site.off f mem).mono_right part).symm⟩

/-- Writable memory is apart from memory that the program never writes. -/
theorem fixed_apart {q c : Word × Nat} {al : Nat} (own : Owned p.readable p.writable al q)
    (fixed : Fixed p.writable c) : Apart q c := fun y hit other => by
  obtain ⟨i, lt, rfl⟩ := Hits.offset hit
  exact fixed _ other (own.write.2 i lt)

/-- The outpoint is not on the stack. -/
theorem FetchSite.pointOff (site : FetchSite p lib H B v coins s w under G o k cell r m) :
    Apart (stackBelow (r 2) (k + 96)) (r 11, 36) :=
  site.still.elim (fixed_apart site.stack) fun both => both.2 _ (by simp)

set_option maxRecDepth 65536 in
/-- The first part of the function. -/
theorem fetchLook (site : FetchSite p lib H B v coins s w under G o k cell r m) :
    Leads p lib ⟨coreRV64FetchCoinBase, r, m⟩ (Reached (coreRV64FetchCoinBase + 82#64)
      fun u heap => FetchOpened p lib H cell v s o r u heap ∧ LeadsTo v s o (u 10) ∧
        Changes [(r 2 - 4448#64, 4448)] m heap) := by
  obtain ⟨stack, taken, off⟩ := site.near
  have link := site.link
  have setting := site.setting
  have cache := site.holds.cache
  have point := site.point
  have view := site.view
  have object := cache.object
  have shown := point.shown
  have pointOff : Apart (r 2 - 4448#64, 4448) (r 11, 36) :=
    site.pointOff.mono site.nearPart
  have offC : ∀ f ∈ s.ranges v, Apart (r 2 - 4448#64, 4448) f := fun f mem =>
    off f (List.mem_append_left _ mem)
  have objectOff := offC _ (.head _)
  have k0 := cache.k0
  have k1 := cache.k1
  have count := cache.count
  have rem := bucket_rem cache o
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, -⟩ := id setting.host
  have start := fun (fin : Memory) (still : Frozen p m fin) => setting.frozen still
  have code' := setting.code .fetchCoin
  rv_run code' 50
  refine leads_pause (known := fun out => Changes [(r 2 - 4448#64, 4448)] m out ∧
    SavedAt r out fetchSaves ∧ readLE out (r 2 - 72#64) 8 = readLE m cell 8) ?_ ?_
  · refine ⟨?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩, ?_⟩ <;> rv_fact
  rintro heap ⟨all, saved, sg⟩
  simp only [SavedAt, and_true] at saved
  obtain ⟨s1, s8, s9, s18, s19, s20, s21, s22⟩ := saved
  have still : Frozen p m heap := changes_frozen all (by simpa using stack.write)
  have point' : OutPointAt p (r 11) o heap :=
    point.copied (changes_copy all (List.forall_mem_singleton.mpr pointOff))
  have vout : readLE m (r 11 + 32#64) 4 = readLE heap (r 11 + 32#64) 4 :=
    (read_copied (changes_copy all (List.forall_mem_singleton.mpr
      (pointOff.mono_right (part_slice (o := 32) (by omega)))))).symm
  have stay := fun (fin : Memory) (changes : Changes [(r 2 - 4448#64, 4448)] m fin) =>
    cache.through (F := []) (Since.changes (H := H) changes
      (List.forall_mem_singleton.mpr taken)).plain
        (by simpa using fun a n mem => offC (a, n) mem)
  have hold := fun (fin : Memory) (changes : Changes [(r 2 - 4448#64, 4448)] m fin) =>
    point.copied (changes_copy changes (List.forall_mem_singleton.mpr pointOff))
  have cache' := stay heap all
  have count := cache'.count
  replace all := fun _ : Unit => all
  have setting := start heap still
  clear code'
  have code' := setting.code .fetchCoin
  rv_run code'
  rv_call (leads_keyHash (o := o) setting) with q out changes1 answer
  have code' := setting.code .fetchCoin
  rv_run code' 72
  rw [rem]
  rv_run code'
  have all : Changes [(r 2 - 4448#64, 4448)] m out := by
    have all := all ()
    rv_fact
  refine leads_known (known := fun q => q 1 = coreRV64FetchCoinBase + 82#64 ∧
    q 2 = r 2 - 96#64 ∧ q 8 = v ∧ q 9 = r 11 ∧ q 10 = v + 368#64 ∧
    q 11 = BitVec.ofNat 64 (s.bucketOf o) ∧ q 12 = r 11 ∧ q 19 = BitVec.ofNat 64 (s.bucketOf o) ∧
    q 20 = outPointHash s.k0 s.k1 o ∧ q 21 = cell ∧ q 22 = v + 368#64 ∧ Keeps fetchSame q r) ?_ ?_
  · refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rv_fact
  rintro z ⟨z1, z2, z8, z9, z10, z11, z12, z19, z20, z21, z22, same⟩
  have part : Part (z 2 - 4176#64, 4176) (r 2 - 4448#64, 4448) := by rw [z2]; region
  have inner : FindSite p lib H v s o cell z out :=
    ⟨setting, by rw [z1]; decide, by rw [z2]; region,
      taken_part ((Since.changes (H := H) all (List.forall_mem_singleton.mpr taken)).owned taken)
        part,
      stay out all, fun f mem => (offC f mem).mono part, z12 ▸ hold out all,
      z12 ▸ pointOff.mono part⟩
  rv_call (leads_findNode inner z10 z11) with t fin changes2 result
  rw [z2] at changes2
  exact reached ⟨⟨⟨setting, by rv_fact, by rv_keeps,
    ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
      by rv_fact, trivial⟩, by rv_fact⟩, by rv_fact, by rv_fact, by rv_fact, by rv_fact, by rv_fact,
    by rv_fact⟩, result, by rv_fact⟩

end BtcLean.Impl.ISA.RV64.Chain
