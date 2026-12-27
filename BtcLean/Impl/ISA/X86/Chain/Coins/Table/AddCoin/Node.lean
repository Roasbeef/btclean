import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.CacheNew
import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.FetchCoin.Site
import BtcLean.Impl.ISA.X86.Chain.Coins.Table.AddCoin.Start
import BtcLean.Impl.ISA.X86.Chain.Coins.Table.AllocateNode

/-!
# `AddCoin` makes a node on x86-64

The function makes a node for a new entry before it looks for the outpoint. So the pool gives a
cell.

Checked claims:

* `storeNode`: the cache has the new node, and nothing else has changed.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (CacheAt CacheEntryAt CacheShape CoinBase Entry Since ViewStep
  cacheRoom cacheRoom_heap changes_copy changes_frozen copy_trans fixed_apart
  part_slice poolParts taken_part)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {B : CoinBase (user p) H}
  {v w fs d : Word} {coins under : UtxoSet} {s : CacheShape} {G : List (Word × Nat)}
  {o : OutPoint} {c : Coin} {r u : Nat → Word} {f g : Flags} {m heap : Memory}

/-- The outpoint is not on the stack. -/
theorem StoreSite.pointOff (site : StoreSite p lib H B v coins s w under G o c d fs r m) :
    Apart (r 4 - 4504#64, 4504) (r 6, 36) := by
  have deep : Part (r 4 - 4504#64, 4504) (r 4 - 4504#64, 4512) := .head (by omega)
  exact site.still.elim (fixed_apart (p := user p) site.stack)
    fun both => (both.2 _ (List.mem_append_right _ (.head _))).mono deep

/-- The outpoint is not in the pool. -/
theorem StoreSite.pointPool (site : StoreSite p lib H B v coins s w under G o c d fs r m) :
    ∀ f ∈ poolParts s.pool s.links s.chunks, Apart (r 6, 36) f := by
  rcases site.still with fixed | ⟨-, off⟩
  · intro f mem
    have pooled := site.holds.cache.pooled
    rcases List.mem_cons.mp mem with rfl | mem
    · exact (fixed_apart (p := user p) pooled.object fixed).symm
    · exact (fixed_apart (p := user p) (pooled.blocks f mem).1 fixed).symm
  · exact site.holds.cache.off_pool fun f mem => (off f (List.mem_append_left _
      (List.mem_append_left _ mem))).symm

/-- The registers and the frame of `AddCoin`, with the arguments in the registers that a call does
not change. -/
structure StoreHeld (p : Permissions) (lib : Library) (H : Heap (UserData p)) (fs v : Word)
    (r u : Nat → Word) (m heap : Memory) : Prop extends StoreFrame p lib H fs r u m heap where
  /-- The cache. -/
  u12 : u 12 = v
  /-- The outpoint. -/
  u13 : u 13 = r 6
  /-- The object of the caller. -/
  u5 : u 5 = r 2
  /-- Whether the caller allows that a coin is replaced. -/
  u14 : u 14 = BitVec.setWidth 64 (BitVec.setWidth 32 (r 1))

/-- The function has the node `x` for a new entry. -/
def StoreNode (p : Permissions) (lib : Library) (H : Heap (UserData p)) (fs v : Word)
    (s : CacheShape) (o : OutPoint) (r : Nat → Word) (m : Memory) (x : Word) (u : Nat → Word)
    (heap : Memory) : Prop :=
  StoreHeld p lib H fs v r u m heap ∧ ∃ free rest links chunks,
    CacheAt (user p) H v (s.allocated x free rest links chunks) heap ∧
      CacheEntryAt (user p) H (.blank x o) heap ∧
      ViewStep (user p) H H.room (s.ranges v) [(r 4 - 4504#64, 4504)] 6 m
        ((s.allocated x free rest links chunks).ranges v) heap ∧ Copy m heap v v 56

set_option maxRecDepth 65536 in
/-- The function makes the node. -/
theorem storeNode (site : StoreSite p lib H B v coins s w under G o c d fs r m)
    (now : StoreOpened p lib H fs r m u heap) (u12 : u 12 = v) (u13 : u 13 = r 6)
    (u5 : u 5 = r 2) (u14 : u 14 = BitVec.setWidth 64 (BitVec.setWidth 32 (r 1))) :
    Leads p lib ⟨coreAMD64AddCoinBase + 82#64, u, g, heap, fs⟩
      (Reached (coreAMD64AddCoinBase + 110#64) fs fun q out =>
        StoreNode p lib H fs v s o r m (q 0) q out) := by
  obtain ⟨frame, changes⟩ := now
  have stack : Owned (reads p) (writes p) 16 (r 4 - 4504#64, 4504) := site.stack
  have taken := site.stackTaken
  have off := site.off
  have u4 := frame.u4
  have df := frame.df
  have host := frame.setting.host
  have offC : ∀ f ∈ s.ranges v, Apart f (r 4 - 4504#64, 4512) := fun f mem =>
    off f (List.mem_append_left _ mem)
  have objectOff := offC _ (.head _)
  have object : Owned (reads p) (writes p) 8 (v, 456) := site.holds.cache.object
  have code' := frame.setting.code .addCoin
  x_run code'
  have push : Changes [(r 4 - 144#64, 64)] heap
      (storeLE 8 (storeLE 8 (storeLE 8 heap (r 4 + 18446744073709551520#64) (r 6))
        (r 4 + 18446744073709551528#64) (v + 384#64)) (r 4 + 18446744073709551472#64)
        6947022#64) := by region
  have facts : readLE (storeLE 8 (storeLE 8 (storeLE 8 heap (r 4 + 18446744073709551520#64) (r 6))
        (r 4 + 18446744073709551528#64) (v + 384#64)) (r 4 + 18446744073709551472#64)
        6947022#64) (r 4 - 96#64) 8 = r 6 ∧
      readLE (storeLE 8 (storeLE 8 (storeLE 8 heap (r 4 + 18446744073709551520#64) (r 6))
        (r 4 + 18446744073709551528#64) (v + 384#64)) (r 4 + 18446744073709551472#64)
        6947022#64) (r 4 - 144#64) 8 = 6947022#64 := ⟨by x_fact, by x_fact⟩
  generalize storeLE 8 (storeLE 8 (storeLE 8 heap (r 4 + 18446744073709551520#64) (r 6))
    (r 4 + 18446744073709551528#64) (v + 384#64)) (r 4 + 18446744073709551472#64)
    6947022#64 = mid at push facts ⊢
  obtain ⟨slot, ret⟩ := facts
  have all : Changes [(r 4 - 4504#64, 4504)] m mid :=
    changes.trans (push.parts (List.forall_mem_singleton.mpr ⟨_, .head _, by region⟩))
  have deep : Part (r 4 - 4504#64, 4504) (r 4 - 4504#64, 4512) := .head (by omega)
  have offN : ∀ f ∈ s.ranges v ++ G, Apart (r 4 - 4504#64, 4504) f := fun f mem =>
    (off f mem).symm.mono deep
  have takenN : H.Owned m (r 4 - 4504#64) 4504 := taken_part taken deep
  obtain ⟨holds, step⟩ := site.holds.quiet all takenN stack.write offN
  have still : Frozen (user p) heap mid := changes_frozen (p := user p) push
    (by simpa using by region)
  have cache := holds.cache
  have takenM := step.through.owned taken off
  have still' := step.point site.point (site.still.imp id fun both => ⟨both.1, fun q mem => by
    rcases List.mem_append.mp mem with mem | mem
    · exact both.2 q (List.mem_append_left _ mem)
    · rw [List.mem_singleton.mp mem]
      exact site.pointOff⟩)
  have part : Part (r 4 - 4296#64, 4160) (r 4 - 4504#64, 4504) := by region
  obtain ⟨j, room⟩ := site.room
  have part' : Part (r 4 - 4296#64, 4160) (r 4 - 4504#64, 4512) := part.trans deep
  have slotOff : Apart (r 4 - 4296#64, 4160) (r 4 - 96#64, 8) := by region
  have owner : Part (v + 384#64, 8) (v, 456) := part_slice (o := 384) (by omega)
  have down : r 4 + 18446744073709551472#64 = r 4 - 144#64 := by bv_omega
  have arg : r 4 + 18446744073709551520#64 = r 4 - 96#64 := by bv_omega
  rw [down, arg]
  have node : NodeSite p lib H s.pool (r 6) o s.cells s.free s.rest s.links s.chunks fs
      (put (put (put u 7 (v + 384#64)) 6 (r 4 - 96#64)) 4 (r 4 - 144#64)) mid := by
    refine ⟨frame.setting.frozen still, ?link, ?df, ?stack, ?top, ?stackTaken, ?owner,
      ?ownerTaken, ?pool, ?arg, ?argTaken, ?key, still'.1, still'.2.imp id And.left,
      cache.pooled, ?stackOff, ?argOff, site.pointPool, ?zero, ?one, ?two, ?room⟩
    all_goals try simp only [↓readPut]
    case link =>
      rw [ret]
      simp only [canonical_literal, Nat.reducePow, Nat.reduceLT]
    case df => x_fact
    case stack => region
    case top => region
    case stackTaken =>
      rw [show r 4 - 144#64 - 4152#64 = r 4 - 4296#64 by bv_omega]
      exact taken_part takenM (by region)
    case owner => region
    case ownerTaken => exact taken_part cache.taken owner
    case pool => exact cache.pool
    case arg => region
    case argTaken => exact taken_part takenM (by region)
    case key => exact slot
    case stackOff =>
      intro g mem
      rw [show r 4 - 144#64 - 4152#64 = r 4 - 4296#64 by bv_omega]
      exact (cache.off_pool (fun f inside => (offC f inside).symm) g mem).mono part'
    case argOff =>
      intro g mem
      exact (cache.off_pool (fun f inside => (offC f inside).symm) g mem).mono (by region)
    case zero =>
      rw [show r 4 - 144#64 - 4152#64 = r 4 - 4296#64 by bv_omega]
      exact ((objectOff.symm.mono part').mono_right owner)
    case one =>
      rw [show r 4 - 144#64 - 4152#64 = r 4 - 4296#64 by bv_omega]
      exact slotOff
    case two =>
      rw [show r 4 - 144#64 - 4152#64 = r 4 - 4296#64 by bv_omega]
      exact site.pointOff.mono part
    case room => exact ⟨j + 1, cacheRoom_heap (step.through.room _ room)⟩
  refine leads_handed (leads_allocateNode node) host.keep ?_
  intro q g1 out top1 kept df1 keeps new same1
  simp only [↓readPut] at top1 ⊢
  rw [ret]
  have q4 : q 4 = r 4 - 136#64 := by rw [top1]; bv_omega
  have q5 : q 5 = r 2 := (kept 5 (by decide)).trans (by simp only [↓readPut]; try exact u5)
  have q12 : q 12 = v := (kept 12 (by decide)).trans (by simp only [↓readPut]; try exact u12)
  have q13 : q 13 = r 6 := (kept 13 (by decide)).trans (by simp only [↓readPut]; try exact u13)
  have q14 : q 14 = BitVec.setWidth 64 (BitVec.setWidth 32 (r 1)) := (kept 14 (by decide)).trans
    (by simp only [↓readPut]; try exact u14)
  have inner : Part (r 4 - 144#64 - 4152#64, 4152) (r 4 - 4504#64, 4504) := by
    rw [show r 4 - 144#64 - 4152#64 = r 4 - 4296#64 by bv_omega]
    region
  have away : ∀ g ∈ s.ranges v, Apart (r 4 - 144#64 - 4152#64, 4152) g := fun g mem =>
    (offN g (List.mem_append_left _ mem)).mono inner
  obtain ⟨free, rest, links, chunks, cache', entry, next, low⟩ :=
    CacheAt.node (S := (r 4 - 144#64 - 4152#64, 4152)) cache holds.means.whole away
      (by simpa only [NewNode, ↓readPut] using new) same1
  have first : ViewStep (user p) H H.room (s.ranges v) [(r 4 - 4504#64, 4504)] 0 m (s.ranges v)
      mid :=
    .beside (Since.changes all (List.forall_mem_singleton.mpr takenN)) step.still
      (Since.changes (H := H) all (List.forall_mem_singleton.mpr takenN)).room
  have both := first.trans next (List.forall_mem_singleton.mpr (.inl
    ⟨_, List.mem_append_right _ (.head _), inner⟩))
  rw [Nat.zero_add] at both
  have lowM : Copy m mid v v 56 := changes_copy all (List.forall_mem_singleton.mpr
    ((offN _ (List.mem_append_left _ (.head _))).mono_right (.head (by omega))))
  have saved : Part (r 4 - 64#64, 72) (r 4 - 4504#64, 4512) := by region
  have kept1 : Copy heap mid (r 4 - 64#64) (r 4 - 64#64) 72 :=
    changes_copy push (List.forall_mem_singleton.mpr (by region))
  have kept2 : Copy mid out (r 4 - 64#64) (r 4 - 64#64) 72 := by
    refine next.copy (taken_part takenM saved) (List.forall_mem_append.mpr
      ⟨fun g mem => (offC g mem).mono_right saved, List.forall_mem_singleton.mpr ?_⟩)
    rw [show r 4 - 144#64 - 4152#64 = r 4 - 4296#64 by bv_omega]
    region
  have after : StoreFrame p lib H fs r q m out :=
    frame.after (still.trans same1) (copy_trans kept2 kept1) df1 (q4.trans u4.symm)
  exact reached ⟨⟨after, q12, q13, q5, q14⟩, free, rest, links, chunks, cache', entry, both,
    copy_trans low lowM⟩

end BtcLean.Impl.ISA.X86.Chain
