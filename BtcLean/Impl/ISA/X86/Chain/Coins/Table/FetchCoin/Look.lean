import BtcLean.Impl.ISA.RV64.Chain.RowWords
import BtcLean.Impl.ISA.X86.Chain.Coins.OutPointHash
import BtcLean.Impl.ISA.X86.Chain.Coins.Table.FetchCoin.Opened
import BtcLean.Impl.ISA.X86.Chain.Coins.Table.FetchCoin.Site
import BtcLean.Impl.ISA.X86.Chain.Coins.Table.FindNode

/-!
# The lookup of `FetchCoin` on x86-64

The first part of the function saves its registers, computes the hash code of the outpoint and
calls `_M_find_before_node`.

Checked claims:

* `fetchLook`: the function reaches the test of the result. Only its stack has changed.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (CacheAt CacheShape CoinBase LeadsTo OutPointAt Since
  below_head changes_copy changes_frozen ofNat_zero taken_part)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {B : CoinBase (user p) H}
  {v w fs : Word} {coins under : UtxoSet} {s : CacheShape} {G : List (Word × Nat)} {o : OutPoint}
  {k : Nat} {r u : Nat → Word} {f : Flags} {m heap : Memory}

set_option maxRecDepth 65536 in
/-- The first part of the function. -/
theorem fetchLook (site : FetchSite p lib H B v coins s w under G o k fs r m) :
    Leads p lib ⟨coreAMD64FetchCoinBase, r, f, m, fs⟩
      (Reached (coreAMD64FetchCoinBase + 101#64) fs fun u heap =>
        FetchOpened p lib H v s o fs r u m heap ∧ LeadsTo v s o (u 0) ∧
          Changes [(r 4 - 4472#64, 4472)] m heap) := by
  obtain ⟨stack, taken, off⟩ := site.near
  have setting := site.setting
  have host := setting.host
  have guard := host.guard
  have guardFixed := host.guardFixed
  have link := site.link
  have df := site.df
  have top := site.top
  have cache := site.holds.cache
  have point := site.point
  have view := site.view
  have object : Owned (reads p) (writes p) 8 (v, 456) := cache.object
  have offC : ∀ f ∈ s.ranges v, Apart f (r 4 - 4472#64, 4480) := fun f mem =>
    off f (List.mem_append_left _ mem)
  have objectOff := offC _ (.head _)
  have pointOff : Apart (r 4 - 4472#64, 4472) (r 6, 36) :=
    site.pointOff.mono (below_head (a := r 4) (j := 4472) (n := k + 112)
      (by have := site.deep; omega))
  have k0 : readLE m (v + 368#64) 8 = s.k0 := cache.k0
  have k1 : readLE m (v + 376#64) 8 = s.k1 := cache.k1
  have count : readLE m (v + 400#64) 8 = BitVec.ofNat 64 s.count := cache.count
  have shown : Shown (reads p) 4 (r 6, 36) := point.shown
  have number : Shown (reads p) 4 (r 6 + 32#64, 4) := by region
  have code' := setting.code .fetchCoin
  have linked := setting.code
  x_run code'
  refine leads_pause (known := fun out => Changes [(r 4 - 4472#64, 4472)] m out ∧
    readLE out (r 4 - 8#64) 8 = r 15 ∧ readLE out (r 4 - 16#64) 8 = r 14 ∧
    readLE out (r 4 - 24#64) 8 = r 13 ∧ readLE out (r 4 - 32#64) 8 = r 12 ∧
    readLE out (r 4 - 40#64) 8 = r 5 ∧ readLE out (r 4 - 48#64) 8 = r 3 ∧
    readLE out (r 4 - 64#64) 8 = readLE m (fs + 40#64) 8 ∧
    readLE out (r 4 - 112#64) 8 = 6951048#64) ?_ ?_
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> x_fact
  rintro heap ⟨all, s15, s14, s13, s12, s5, s3, sg, return_⟩
  have still : Frozen (user p) m heap := changes_frozen (p := user p) all
    (by simpa using stack.write)
  have point' : OutPointAt (user p) (r 6) o heap :=
    point.copied (changes_copy all (List.forall_mem_singleton.mpr pointOff))
  have code'' := (site.setting.code.frozen still) .fetchCoin
  have linked' := site.setting.code.frozen still
  clear code' linked
  refine leads_after (leads_outPointHash (o := o) host linked'
    ⟨?link, ?df, ?stack, ?top, ?txid, ?bytes, ?vout, ?apart⟩) host.keep
    fun q g1 out top1 kept df1 changes1 answer same1 => ?back
  case link =>
    simp only [↓readPut]
    rw [show r 4 + 18446744073709551504#64 = r 4 - 112#64 by bv_omega, return_]
    simp only [canonical_literal, Nat.reducePow, Nat.reduceLT]
  case df => x_fact
  case stack => simp only [↓readPut]; region
  case top => simp only [↓readPut]; region
  case txid => simp only [↓readPut]; region
  case bytes => simp only [↓readPut]; exact point'.txid
  case vout =>
    simp only [↓readPut]
    rw [point.vout]
    exact narrow_wide _
  case apart =>
    simp only [↓readPut]
    region
  try simp only [↓readPut, addLiterals, subLiteral, BitVec.add_assoc] at top1 changes1 answer
  simp only [↓readPut, readMemory]
  rw [show r 4 + 18446744073709551480#64 = r 4 - 136#64 by bv_omega] at changes1
  have total : Changes [(r 4 - 4472#64, 4472)] m out :=
    (all.parts (List.forall_mem_singleton.mpr ⟨_, .head _, .refl⟩)).trans
      (changes1.parts (List.forall_mem_singleton.mpr ⟨_, .head _, by region⟩))
  have q3 : q 3 = v := (kept 3 (by decide)).trans (by simp only [↓readPut]; try exact view)
  have q4 : q 4 = r 4 - 104#64 := by rw [top1]; bv_omega
  have q5 : q 5 = r 5 := (kept 5 (by decide)).trans (by simp only [↓readPut])
  have q12 : q 12 = r 6 := (kept 12 (by decide)).trans (by simp only [↓readPut])
  have q14 : q 14 = v + 368#64 := (kept 14 (by decide)).trans
    (by simp only [↓readPut]; try rw [view])
  have step := Since.changes (H := H) (total.parts
    (List.forall_mem_singleton.mpr ⟨_, .head _, .head (show 4472 ≤ 4480 by omega)⟩))
    (List.forall_mem_singleton.mpr taken)
  have cache' : CacheAt (user p) H v s out :=
    cache.through (F := []) step.plain (by simpa using fun a n mem => (offC (a, n) mem).symm)
  have countOut : readLE out (v + 400#64) 8 = BitVec.ofNat 64 s.count := cache'.count
  have few := cache.few
  have lt := CacheShape.bucket_lt cache.some o
  have rem : RV64.Chain.outPointHash s.k0 s.k1 o % BitVec.ofNat 64 s.count =
      BitVec.ofNat 64 (s.bucketOf o) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_umod, toNat_small (by omega), toNat_small (by omega), CacheShape.bucketOf]
  have nonzero : ¬BitVec.ofNat 64 s.count = 0#64 := fun zero =>
    absurd (ofNat_zero (by omega) zero) (by have := cache.some; omega)
  have object' : Owned (reads p) (writes p) 8 (v, 456) := cache'.object
  have code3 := (linked'.frozen same1) .fetchCoin
  have linked3 := linked'.frozen same1
  clear code'' linked'
  x_run code3
  rw [rem]
  have ret : readLE (storeLE 8 out (r 4 + 18446744073709551504#64) 6951077#64) (r 4 - 112#64) 8 =
      6951077#64 := by x_fact
  have push : Changes [(r 4 - 112#64, 8)] out
      (storeLE 8 out (r 4 + 18446744073709551504#64) 6951077#64) := by region
  generalize storeLE 8 out (r 4 + 18446744073709551504#64) 6951077#64 = mid at ret push linked3 ⊢
  have total' : Changes [(r 4 - 4472#64, 4472)] m mid :=
    total.trans (push.parts (List.forall_mem_singleton.mpr ⟨_, .head _, by region⟩))
  have step' := Since.changes (H := H) (total'.parts
    (List.forall_mem_singleton.mpr ⟨_, .head _, .head (show 4472 ≤ 4480 by omega)⟩))
    (List.forall_mem_singleton.mpr taken)
  have cacheMid : CacheAt (user p) H v s mid := cache.through (F := []) step'.plain
    (by simpa using fun a n mem => (offC (a, n) mem).symm)
  have pointMid : OutPointAt (user p) (r 6) o mid :=
    point.copied (changes_copy total' (List.forall_mem_singleton.mpr pointOff))
  have part : Part (r 4 - 200#64, 96) (r 4 - 4472#64, 4480) := by region
  refine leads_after (leads_findNode (H := H) (v := v) (s := s) (o := o) ?inner ?table ?bucket)
    host.keep
    fun t g2 fin top2 kept2 df2 changes2 result same2 => ?back2
  case inner =>
    refine ⟨host, linked3, ?link2, ?df2, ?stack2, ?top2, ?taken2, cacheMid, ?off2, ?point2,
      ?pointOff2⟩
    case link2 =>
      simp only [↓readPut]
      rw [show r 4 + 18446744073709551504#64 = r 4 - 112#64 by bv_omega, ret]
      simp only [canonical_literal, Nat.reducePow, Nat.reduceLT]
    case df2 => x_fact
    case stack2 => simp only [↓readPut]; region
    case top2 => simp only [↓readPut]; region
    case taken2 =>
      simp only [↓readPut]
      exact taken_part (step'.plain.owned (F := []) taken (by simp)) (by region)
    case off2 =>
      intro g mem
      simp only [↓readPut, subLiteral]
      rw [show r 4 + 18446744073709551504#64 + 18446744073709551528#64 = r 4 - 200#64 by bv_omega]
      exact (offC g mem).symm.mono part
    case point2 => simp only [↓readPut]; exact pointMid
    case pointOff2 =>
      simp only [↓readPut, subLiteral]
      rw [show r 4 + 18446744073709551504#64 + 18446744073709551528#64 = r 4 - 200#64 by bv_omega]
      exact pointOff.mono (by region)
  case table => x_fact
  case bucket => x_fact
  try simp only [↓readPut, addLiterals, subLiteral, BitVec.add_assoc] at top2 changes2
  rw [show r 4 + 18446744073709551416#64 = r 4 - 200#64 by bv_omega] at changes2
  simp only [↓readPut]
  rw [show r 4 + 18446744073709551504#64 = r 4 - 112#64 by bv_omega, ret]
  have later : Changes [(r 4 - 200#64, 96)] heap fin :=
    ((changes1.parts (List.forall_mem_singleton.mpr ⟨_, .head _, by region⟩)).trans
      (push.parts (List.forall_mem_singleton.mpr ⟨_, .head _, by region⟩))).trans
      (changes2.parts (List.forall_mem_singleton.mpr ⟨_, .head _, by region⟩))
  have near : Changes [(r 4 - 4472#64, 4472)] heap fin :=
    later.parts (List.forall_mem_singleton.mpr ⟨_, .head _, by region⟩)
  have low : Copy heap fin (r 4 - 64#64) (r 4 - 64#64) 72 :=
    changes_copy later (List.forall_mem_singleton.mpr (by region))
  have back : readLE heap (r 4) 8 = readLE m (r 4) 8 :=
    read_copied (changes_copy all (List.forall_mem_singleton.mpr (by region)))
  have start : FetchFrame p lib H fs r t m heap :=
    ⟨site.setting.frozen still, df2, by rw [top2]; bv_omega, back, s15, s14, s13, s12, s5, s3,
      sg.trans (Frozen.read still guardFixed).symm⟩
  have frame := start.after (changes_frozen (p := user p) near (by simpa using stack.write))
    low df2 rfl
  refine reached ⟨⟨frame, ?_, ?_, ?_, ?_, ?_⟩, result, all.trans near⟩
  · exact (kept2 3 (by decide)).trans (by simp only [↓readPut]; try exact q3)
  · exact (kept2 12 (by decide)).trans (by simp only [↓readPut]; try exact q12)
  · exact (kept2 13 (by decide)).trans (by simp only [↓readPut])
  · exact (kept2 14 (by decide)).trans (by simp only [↓readPut]; try exact q14)
  · exact (kept2 15 (by decide)).trans (by simp only [↓readPut])

end BtcLean.Impl.ISA.X86.Chain
