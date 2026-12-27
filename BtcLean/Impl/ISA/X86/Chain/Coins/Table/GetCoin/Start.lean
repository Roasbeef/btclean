import BtcLean.Impl.ISA.X86.Chain.Coins.Table.FetchCoin
import BtcLean.Impl.ISA.X86.Chain.Coins.Table.GetCoin.Frame
import BtcLean.Impl.ISA.X86.Chain.Coins.Table.GetCoin.Site

/-!
# `GetCoin` of a cache gets the entry on x86-64

The function saves its registers and calls `FetchCoin`.

Checked claims:

* `giveStart`: the function reaches the test of the result with the entry of the outpoint.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (CoinBase ViewStep below_apart below_head below_owned below_part
  cacheRoom cacheRoom_less changes_frozen copy_slice fixed_copy stackBelow taken_part)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {B : CoinBase (user p) H}
  {coins : UtxoSet} {F : List (Word × Nat)} {o : OutPoint} {k : Nat} {fs : Word}
  {r : Nat → Word} {f : Flags} {m : Memory}

set_option maxRecDepth 65536 in
/-- The first part of the function. -/
theorem giveStart (gets : GetsCoins B k lib fs m) (site : GiveSite p lib H B coins F o k fs r m) :
    Leads p lib ⟨coreAMD64CacheGetCoinBase, r, f, m, fs⟩
      (Reached (coreAMD64CacheGetCoinBase + 42#64) fs fun u heap =>
        GiveFrame p lib H fs r u m heap ∧ GiveStarted p H B coins F o k r m (u 0) heap) := by
  obtain ⟨stack, low, part⟩ := site.low
  have setting := site.setting
  have df := site.df
  have host := setting.host
  have guard := host.guard
  have guardFixed := host.guardFixed
  have top := site.top
  have deep := site.deep
  have round := site.round
  have later : ∀ out, Frozen (user p) m out → GetsCoins B k lib fs out :=
    fun _ still => gets.frozen still
  clear gets
  obtain ⟨short, s, w, under, G, eq, view⟩ := site.view
  have siteOff := site.off
  have siteStill := site.still
  rw [eq] at siteOff siteStill ⊢
  have code' := setting.code .cacheGetCoin
  x_run code'
  have all : Changes [(r 4 - 96#64, 96)] m
      (storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 m
        (r 4 + 18446744073709551608#64) (r 15)) (r 4 + 18446744073709551600#64) (r 14))
        (r 4 + 18446744073709551592#64) (r 13)) (r 4 + 18446744073709551584#64) (r 12))
        (r 4 + 18446744073709551576#64) (r 5)) (r 4 + 18446744073709551568#64) (r 3))
        (r 4 + 18446744073709551552#64) (readLE m (fs + 40#64) 8))
        (r 4 + 18446744073709551520#64) 6951434#64) := by region
  generalize eq' : storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8
      (storeLE 8 m (r 4 + 18446744073709551608#64) (r 15))
      (r 4 + 18446744073709551600#64) (r 14)) (r 4 + 18446744073709551592#64) (r 13))
      (r 4 + 18446744073709551584#64) (r 12)) (r 4 + 18446744073709551576#64) (r 5))
      (r 4 + 18446744073709551568#64) (r 3))
      (r 4 + 18446744073709551552#64) (readLE m (fs + 40#64) 8))
      (r 4 + 18446744073709551520#64) 6951434#64 = mid at all ⊢
  have ret : readLE mid (r 4 - 96#64) 8 = 6951434#64 := by rw [← eq']; x_fact
  have s15 : readLE mid (r 4 - 8#64) 8 = r 15 := by rw [← eq']; x_fact
  have s14 : readLE mid (r 4 - 16#64) 8 = r 14 := by rw [← eq']; x_fact
  have s13 : readLE mid (r 4 - 24#64) 8 = r 13 := by rw [← eq']; x_fact
  have s12 : readLE mid (r 4 - 32#64) 8 = r 12 := by rw [← eq']; x_fact
  have s5 : readLE mid (r 4 - 40#64) 8 = r 5 := by rw [← eq']; x_fact
  have s3 : readLE mid (r 4 - 48#64) 8 = r 3 := by rw [← eq']; x_fact
  have sg : readLE mid (r 4 - 64#64) 8 = readLE m (fs + 40#64) 8 := by rw [← eq']; x_fact
  have back : readLE mid (r 4) 8 = readLE m (r 4) 8 := by rw [← eq']; x_fact
  clear eq'
  rw [show r 4 + 18446744073709551520#64 = r 4 - 96#64 by bv_omega]
  have wide : Part (r 4 - 104#64, 104) (r 4 - BitVec.ofNat 64 (k + 208), k + 216) :=
    low.trans (.head (by omega))
  have pushed : Part (r 4 - 96#64, 96) (r 4 - 104#64, 104) := by region
  have takenF := taken_part site.stackTaken wide
  have off := fun f mem => ((siteOff f mem).mono_right wide).symm
  have write : RV64.Span (writes p) (r 4 - 104#64) 104 := stack.write
  obtain ⟨holds, first⟩ := view.quiet (all.parts (qs := [(r 4 - 104#64, 104)])
    (List.forall_mem_singleton.mpr ⟨_, .head _, pushed⟩)) takenF write off
  have first' : ViewStep (user p) H (cacheRoom B (r 7)) (s.ranges (r 7) ++ G)
      [stackBelow (r 4) (k + 208)] 0 m (s.ranges (r 7) ++ G) mid :=
    first.parts (List.forall_mem_singleton.mpr ⟨_, .head _, low⟩)
  obtain ⟨point, still⟩ := first'.point site.point (siteStill.imp id fun both =>
    ⟨both.1, fun q mem => (List.mem_append.mp mem).elim
      (fun mem => both.2 q (List.mem_append_left _ mem)) fun mem => by
        rw [List.mem_singleton.mp mem]
        exact (both.2 _ (List.mem_append_right _ (.head _))).mono (.head (by omega))⟩)
  have setting' := site.setting.frozen first.still
  have lowIn : Part (stackBelow (r 4 - BitVec.ofNat 64 96) (k + 112))
      (stackBelow (r 4) (k + 208)) := below_part (by omega)
  obtain ⟨takenH, offH⟩ := first'.stays site.stackTaken siteOff
  have down : r 4 - 96#64 - BitVec.ofNat 64 (k + 112) = r 4 - BitVec.ofNat 64 (k + 208) := by
    rw [show k + 208 = k + 112 + 96 from rfl, BitVec.ofNat_add,
      show BitVec.ofNat 64 96 = 96#64 from rfl]
    generalize BitVec.ofNat 64 (k + 112) = y
    bv_omega
  have inner : FetchSite p lib H B (r 7) coins s w under G o k fs
      (put (put (put r 4 (r 4 - 96#64)) 3 (r 2)) 0 0#64) mid := by
    refine ⟨setting', ?link, ?df, ?stack, ?top, ?stackTaken, by omega, by omega, holds, ?off,
      site.target, ?view, ?point, ?still, ?room⟩
    all_goals try simp only [↓readPut]
    case link =>
      rw [ret]
      simp only [canonical_literal, Nat.reducePow, Nat.reduceLT]
    case df => x_fact
    case stack => exact below_owned (p := user p) site.stack (by omega) (by omega)
    case top =>
      have := stack.toShown
      region
    case stackTaken =>
      rw [down]
      exact taken_part takenH (.head (by omega))
    case off =>
      rw [down]
      exact fun f mem => (siteOff f mem).mono_right (.head (by omega))
    case point => exact point
    case still =>
      rw [down]
      refine still.imp id fun both => ⟨both.1, fun c mem => ?_⟩
      rcases List.mem_append.mp mem with mem | mem
      · exact both.2 c (List.mem_append_left _ mem)
      · rw [List.mem_singleton.mp mem]
        exact (both.2 _ (List.mem_append_right _ (.head _))).mono (.head (by omega))
    case room => exact site.room.imp fun j room => cacheRoom_less (first.through.room _ room)
  refine leads_handed (leads_fetchCoin (later mid first.still) inner) host.keep ?_
  intro q g heap top' kept' df' _ done frozen
  simp only [↓readPut] at top' done ⊢
  obtain ⟨z, G', holds', next, found⟩ := done
  rw [ret]
  have copy : Copy mid heap (r 4 - 64#64) (r 4 - 64#64) 72 := by
    have fits : (r 4 - BitVec.ofNat 64 (k + 208)).toNat + (k + 208) ≤ 2 ^ 64 := site.stack.write.1
    have inside : Part (r 4 - 64#64, 72) (r 4 - 104#64, 112) := by region
    refine next.copy (taken_part takenH (inside.trans part)) (List.forall_mem_append.mpr
      ⟨fun f mem => (siteOff f mem).mono_right (inside.trans part),
        List.forall_mem_singleton.mpr ?_⟩)
    exact (below_apart (a := r 4 - 96#64) (j := k + 112) (n := 104) (by omega)).mono_right
      (by region)
  have q4 : q 4 = r 4 - 88#64 := by
    rw [top', BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.sub_eq_add_neg]
    rfl
  have q3 : q 3 = r 2 := (kept' 3 (by decide)).trans (by simp only [↓readPut])
  have frame : GiveFrame p lib H fs r q m heap := by
    have guardNow : readLE mid (fs + 40#64) 8 = readLE m (fs + 40#64) 8 :=
      read_copied (fixed_copy (p := user p) first.still guardFixed)
    have guardThen : readLE heap (fs + 40#64) 8 = readLE mid (fs + 40#64) 8 :=
      read_copied (fixed_copy (p := user p) frozen guardFixed)
    have word : ∀ o : Nat, o + 8 ≤ 72 → readLE heap (r 4 - 64#64 + BitVec.ofNat 64 o) 8 =
        readLE mid (r 4 - 64#64 + BitVec.ofNat 64 o) 8 := fun o fit =>
      read_copied (copy_slice copy (o := o) (k := 8) fit)
    have at_ : ∀ o d : Nat, d + o = 64 →
        r 4 - 64#64 + BitVec.ofNat 64 o = r 4 - BitVec.ofNat 64 d := fun o d sum => by
      rw [show (64#64 : Word) = BitVec.ofNat 64 d + BitVec.ofNat 64 o by
        rw [← BitVec.ofNat_add, sum]]
      generalize BitVec.ofNat 64 o = x
      generalize BitVec.ofNat 64 d = y
      bv_omega
    have save : ∀ o d : Nat, o + 8 ≤ 72 → d + o = 64 →
        readLE heap (r 4 - BitVec.ofNat 64 d) 8 = readLE mid (r 4 - BitVec.ofNat 64 d) 8 :=
      fun o d fit sum => at_ o d sum ▸ word o fit
    have link' : readLE heap (r 4) 8 = readLE mid (r 4) 8 := by
      have := word 64 (by omega)
      rwa [show r 4 - 64#64 + BitVec.ofNat 64 64 = r 4 from BitVec.sub_add_cancel _ _] at this
    exact ⟨setting'.frozen frozen, df', q4, q3, link'.trans back,
      (save 56 8 (by omega) rfl).trans s15, (save 48 16 (by omega) rfl).trans s14,
      (save 40 24 (by omega) rfl).trans s13, (save 32 32 (by omega) rfl).trans s12,
      (save 24 40 (by omega) rfl).trans s5, (save 16 48 (by omega) rfl).trans s3,
      (save 0 64 (by omega) rfl).trans (sg.trans (guardThen.trans guardNow).symm)⟩
  have all' := first'.trans next (List.forall_mem_singleton.mpr
    (.inl ⟨_, List.mem_append_right _ (.head _), by
      change Part (r 4 - 96#64 - BitVec.ofNat 64 (k + 112), k + 112) _
      rw [down]
      exact .head (by omega)⟩))
  rw [Nat.zero_add] at all'
  exact reached ⟨frame, z, _, under, G', holds', all', found⟩

end BtcLean.Impl.ISA.X86.Chain
