import BtcLean.Impl.ISA.RV64.Chain.RowWords
import BtcLean.Impl.ISA.X86.Chain.Coins.OutPointHash
import BtcLean.Impl.ISA.X86.Chain.Coins.Table.AddCoin.Node
import BtcLean.Impl.ISA.X86.Chain.Coins.Table.FindNode

/-!
# The lookup of `AddCoin` on x86-64

Checked claims:

* `StoreNode.quiet`: the new node survives changes of the stack below the frame.
* `storeSize`: the function reads the size of the table.
* `storeFind`: the function finds the entry of the outpoint, or the cache has no such entry.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (CacheAt CacheEntryAt CacheShape CoinBase Entry LeadsTo
  OutPointAt Since changes_copy changes_frozen copy_trans frontOf ofNat_zero part_slice
  taken_part)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {B : CoinBase (user p) H}
  {v w x fs d : Word} {coins under : UtxoSet} {s : CacheShape} {G : List (Word × Nat)}
  {o : OutPoint} {c : Coin} {r u q : Nat → Word} {f g : Flags} {m heap out : Memory}

/-- The state after changes of the stack below the saved registers. -/
theorem StoreNode.quiet (site : StoreSite p lib H B v coins s w under G o c d fs r m)
    (now : StoreNode p lib H fs v s o r m x u heap)
    (changes : Changes [(r 4 - 4504#64, 4440)] heap out) (df : Forward q) (top : q 4 = u 4)
    (kept : Keeps [5, 12, 13, 14] q u) : StoreNode p lib H fs v s o r m x q out := by
  obtain ⟨held, free, rest, links, chunks, cache, entry, step, low⟩ := now
  have stack := site.stack
  have part : Part (r 4 - 4504#64, 4440) (r 4 - 4504#64, 4504) := by region
  have deep : Part (r 4 - 4504#64, 4440) (r 4 - 4504#64, 4512) := .head (by omega)
  have offC : ∀ f ∈ s.ranges v, Apart f (r 4 - 4504#64, 4512) := fun f mem =>
    site.off f (List.mem_append_left _ mem)
  obtain ⟨takenH, offH⟩ := step.stays site.stackTaken offC
  have still : Frozen (user p) heap out := changes_frozen (p := user p) changes
    (by simpa using by region)
  have since : Since H [] [(r 4 - 4504#64, 4440)] 0 heap out := Since.changes (H := H) changes
    (List.forall_mem_singleton.mpr (taken_part takenH deep))
  have slotOff := fun f mem => (offH f mem).symm.mono deep
  have cache' := cache.through (F := []) since.plain (List.forall_mem_singleton.mpr slotOff)
  have lone : (Entry.blank x o).range ∈ (s.allocated x free rest links chunks).cells :=
    CacheShape.lone_cell (List.mem_append_right _ (.head _))
  have entry' := entry.lone rfl (F := []) since.plain (by simp) (by
    simpa using ((cache.pooled.off (CacheShape.cell_mem lone) (cache.off_pool slotOff)).mono_right
      (part_slice (o := 8) (k := 112) (by omega))))
  have saved : Part (r 4 - 64#64, 72) (r 4 - 4504#64, 4512) := by region
  have frame : StoreFrame p lib H fs r q m out :=
    held.toStoreFrame.after still (changes_copy changes (List.forall_mem_singleton.mpr
      (by region))) df top
  refine ⟨⟨frame, (kept 12 (by decide)).trans held.u12, (kept 13 (by decide)).trans held.u13,
    (kept 5 (by decide)).trans held.u5, (kept 14 (by decide)).trans held.u14⟩, free, rest, links,
    chunks, cache', entry', step.trans (.beside since still since.room)
      (List.forall_mem_singleton.mpr (.inl ⟨_, List.mem_append_right _ (.head _), part⟩)),
    copy_trans ?_ low⟩
  exact changes_copy changes (List.forall_mem_singleton.mpr
    ((slotOff _ (.head _)).mono_right (.head (by omega))))

/-- The new node is not on the stack. -/
theorem StoreNode.cellOff (site : StoreSite p lib H B v coins s w under G o c d fs r m)
    (now : StoreNode p lib H fs v s o r m x u heap) :
    Apart (r 4 - 4504#64, 4512) (x, 120) := by
  obtain ⟨-, free, rest, links, chunks, cache, -, step, -⟩ := now
  obtain ⟨-, offH⟩ := step.stays site.stackTaken fun f mem =>
    site.off f (List.mem_append_left _ mem)
  have lone : (x, 120) ∈ (s.allocated x free rest links chunks).cells :=
    CacheShape.lone_cell (List.mem_append_right _ (.head _))
  exact cache.pooled.off (CacheShape.cell_mem lone)
    (cache.off_pool fun f mem => (offH f mem).symm)

/-- The registers and the memory before the lookup. -/
structure StoreLook (p : Permissions) (lib : Library) (H : Heap (UserData p)) (fs v : Word)
    (s : CacheShape) (o : OutPoint) (r : Nat → Word) (m : Memory) (x : Word) (u : Nat → Word)
    (heap : Memory) : Prop where
  /-- The new node. -/
  node : StoreNode p lib H fs v s o r m x u heap
  /-- Its address. -/
  u15 : u 15 = x
  /-- The outpoint in the node. -/
  u8 : u 8 = x + 8#64
  /-- The number of the output. -/
  u1 : BitVec.setWidth 32 (u 1) = o.vout.toBitVec

/-- The cache has no entry for the outpoint. RSI has the bucket and R10 has the hash code. -/
def StoreMissing (p : Permissions) (lib : Library) (H : Heap (UserData p)) (fs v : Word)
    (s : CacheShape) (o : OutPoint) (r : Nat → Word) (m : Memory) (x : Word) (u : Nat → Word)
    (heap : Memory) : Prop :=
  StoreNode p lib H fs v s o r m x u heap ∧ u 15 = x ∧ (∀ e ∈ s.entries, e.key ≠ o) ∧
    u 6 = BitVec.ofNat 64 (s.bucketOf o) ∧ u 10 = RV64.Chain.outPointHash s.k0 s.k1 o ∧
    readLE heap (r 4 - 128#64) 8 = v + 368#64

/-- The function has found the entry of the outpoint. -/
def StoreFound (p : Permissions) (lib : Library) (H : Heap (UserData p)) (fs v : Word)
    (s : CacheShape) (o : OutPoint) (r : Nat → Word) (m : Memory) (x : Word) (u : Nat → Word)
    (heap : Memory) : Prop :=
  StoreNode p lib H fs v s o r m x u heap ∧ u 15 = x ∧
    ∃ xs e ys, s.entries = xs ++ e :: ys ∧ e.key = o ∧ u 3 = e.node

set_option maxRecDepth 65536 in
/-- The function loads the size of the table. -/
theorem storeSize (site : StoreSite p lib H B v coins s w under G o c d fs r m)
    (now : StoreNode p lib H fs v s o r m (u 0) u heap) :
    Leads p lib ⟨coreAMD64AddCoinBase + 110#64, u, f, heap, fs⟩
      (Reached (coreAMD64AddCoinBase + 507#64) fs (StoreLook p lib H fs v s o r m (u 0))) := by
  have node := now
  obtain ⟨held, free, rest, links, chunks, cache, entry, step, low⟩ := now
  have code' := held.setting.code .addCoin
  have u4 := held.u4
  have u12 := held.u12
  have df := held.df
  have stack := site.stack
  have object : Owned (reads p) (writes p) 8 (v, 456) := cache.object
  have own : Owned (reads p) (writes p) 8 (u 0, 120) := entry.own
  have offS := node.cellOff site
  have offV : Apart (v, 456) (r 4 - 4504#64, 4512) := site.off _ (.head _)
  have empty : readLE heap (v + 416#64) 8 = 0#64 → readLE heap (v + 408#64) 8 = 0#64 := by
    intro zero
    have size := cache.size_nat
    rw [zero] at size
    obtain ⟨slot, row, -⟩ := cache.row
    have none : (s.allocated (u 0) free rest links chunks).nodes = [] :=
      List.map_eq_nil_iff.mpr (List.length_eq_zero_iff.mp size.symm)
    have chain := row.chain
    rwa [none] at chain
  have vout : BitVec.setWidth 32 (readLE heap (u 0 + 40#64) 4) = o.vout.toBitVec := by
    rw [show u 0 + 40#64 = u 0 + 8#64 + 32#64 by bv_omega, entry.key.vout]
    exact narrow_wide _
  have go (q : Nat → Word) (out : Memory) (g : Flags)
      (changes : Changes [(r 4 - 4504#64, 4440)] heap out) (dfq : Forward q) (q4 : q 4 = u 4)
      (kept : Keeps [5, 12, 13, 14] q u) (q15 : q 15 = u 0) (q8 : q 8 = u 0 + 8#64)
      (q1 : q 1 = readLE heap (u 0 + 40#64) 4) :
      Leads p lib ⟨coreAMD64AddCoinBase + 507#64, q, g, out, fs⟩
        (Reached (coreAMD64AddCoinBase + 507#64) fs (StoreLook p lib H fs v s o r m (u 0))) :=
    reached ⟨node.quiet site changes dfq q4 kept, q15, q8, q1 ▸ vout⟩
  clear node cache entry step low held
  x_run code' 507
  have slot : Changes [(r 4 - 4504#64, 4440)] heap
      (storeLE 8 heap (r 4 + 18446744073709551536#64) (u 0)) := by region
  have size : readLE (storeLE 8 heap (r 4 + 18446744073709551536#64) (u 0)) (v + 416#64) 8 =
      readLE heap (v + 416#64) 8 := read_copied (changes_copy slot
    (List.forall_mem_singleton.mpr (by region)))
  have head : readLE (storeLE 8 heap (r 4 + 18446744073709551536#64) (u 0)) (v + 408#64) 8 =
      readLE heap (v + 408#64) 8 := read_copied (changes_copy slot
    (List.forall_mem_singleton.mpr (by region)))
  generalize storeLE 8 heap (r 4 + 18446744073709551536#64) (u 0) = mid at slot size head code' ⊢
  refine leads_branch (fun zero => ?_) fun some => ?_
  · have none := empty zero
    x_run code' 507
    exact go _ _ _ slot (by x_fact) (by x_fact)
      (fun i mem => by
        obtain rfl | rfl | rfl | rfl : i = 5 ∨ i = 12 ∨ i = 13 ∨ i = 14 := by simpa using mem
        all_goals rfl) (by x_fact) (by x_fact) (by x_fact)
  · x_run code' 507
    exact go _ _ _ slot (by x_fact) (by x_fact)
      (fun i mem => by
        obtain rfl | rfl | rfl | rfl : i = 5 ∨ i = 12 ∨ i = 13 ∨ i = 14 := by simpa using mem
        all_goals rfl) (by x_fact) (by x_fact) (by x_fact)

set_option maxRecDepth 65536 in
/-- The function computes the hash code and looks in the bucket. -/
theorem storeFind (site : StoreSite p lib H B v coins s w under G o c d fs r m)
    (now : StoreLook p lib H fs v s o r m x u heap) :
    Leads p lib ⟨coreAMD64AddCoinBase + 507#64, u, f, heap, fs⟩ fun t =>
      Reached (coreAMD64AddCoinBase + 233#64) fs (StoreFound p lib H fs v s o r m x) t ∨
      Reached (coreAMD64AddCoinBase + 585#64) fs (StoreMissing p lib H fs v s o r m x) t := by
  obtain ⟨node, u15, u8, u1⟩ := now
  have offS := node.cellOff site
  obtain ⟨held, free, rest, links, chunks, cache, entry, step, low⟩ := id node
  generalize eq : s.allocated x free rest links chunks = t at cache
  have setting := held.setting
  have host := setting.host
  have code' := setting.code .addCoin
  have u4 := held.u4
  have u12 := held.u12
  have df := held.df
  have stack := site.stack
  have object : Owned (reads p) (writes p) 8 (v, 456) := cache.object
  have offV : Apart (v, 456) (r 4 - 4504#64, 4512) := site.off _ (.head _)
  have k0 : readLE heap (v + 368#64) 8 = s.k0 := cache.k0.trans (eq ▸ rfl)
  have k1 : readLE heap (v + 376#64) 8 = s.k1 := cache.k1.trans (eq ▸ rfl)
  have point : OutPointAt (user p) (x + 8#64) o heap := entry.key
  have shown : Shown (reads p) 4 (x + 8#64, 36) := point.shown
  have number : Shown (reads p) 4 (x + 8#64 + 32#64, 4) := by region
  have offP : Apart (r 4 - 4504#64, 4512) (x + 8#64, 36) :=
    offS.mono_right (part_slice (o := 8) (by omega))
  clear entry step low cache
  x_run code'
  have push : Changes [(r 4 - 144#64, 32)] heap
      (storeLE 8 (storeLE 8 (storeLE 8 heap (r 4 + 18446744073709551496#64) (x + 8#64))
        (r 4 + 18446744073709551488#64) (v + 368#64)) (r 4 + 18446744073709551472#64)
        6947461#64) := by region
  have facts : readLE (storeLE 8 (storeLE 8 (storeLE 8 heap (r 4 + 18446744073709551496#64)
        (x + 8#64)) (r 4 + 18446744073709551488#64) (v + 368#64))
        (r 4 + 18446744073709551472#64) 6947461#64) (r 4 - 120#64) 8 = x + 8#64 ∧
      readLE (storeLE 8 (storeLE 8 (storeLE 8 heap (r 4 + 18446744073709551496#64)
        (x + 8#64)) (r 4 + 18446744073709551488#64) (v + 368#64))
        (r 4 + 18446744073709551472#64) 6947461#64) (r 4 - 128#64) 8 = v + 368#64 ∧
      readLE (storeLE 8 (storeLE 8 (storeLE 8 heap (r 4 + 18446744073709551496#64)
        (x + 8#64)) (r 4 + 18446744073709551488#64) (v + 368#64))
        (r 4 + 18446744073709551472#64) 6947461#64) (r 4 - 144#64) 8 = 6947461#64 :=
    ⟨by x_fact, by x_fact, by x_fact⟩
  generalize storeLE 8 (storeLE 8 (storeLE 8 heap (r 4 + 18446744073709551496#64) (x + 8#64))
    (r 4 + 18446744073709551488#64) (v + 368#64)) (r 4 + 18446744073709551472#64)
    6947461#64 = mid at push facts ⊢
  obtain ⟨keySlot, tableSlot, ret⟩ := facts
  have down : r 4 + 18446744073709551472#64 = r 4 - 144#64 := by bv_omega
  rw [down]
  have still : Frozen (user p) heap mid := changes_frozen (p := user p) push
    (by simpa using by region)
  have point' : OutPointAt (user p) (x + 8#64) o mid :=
    point.copied (changes_copy push (List.forall_mem_singleton.mpr
      (offP.mono (by region))))
  have linked' := held.setting.code.frozen still
  refine leads_after (leads_outPointHash (o := o) host linked'
    ⟨?link, ?df, ?stack, ?top, ?txid, ?bytes, ?vout, ?apart⟩) host.keep
    fun q g1 out top1 kept df1 changes1 answer same1 => ?back
  case link =>
    simp only [↓readPut]
    rw [ret]
    simp only [canonical_literal, Nat.reducePow, Nat.reduceLT]
  case df => x_fact
  case stack => simp only [↓readPut]; region
  case top => simp only [↓readPut]; region
  case txid => simp only [↓readPut]; region
  case bytes => simp only [↓readPut]; exact point'.txid
  case vout =>
    simp only [↓readPut]
    exact u1
  case apart =>
    simp only [↓readPut]
    exact (offP.mono (by region)).mono_right (by region)
  try simp only [↓readPut, addLiterals, subLiteral, BitVec.add_assoc] at top1 changes1 answer
  simp only [↓readPut, readMemory]
  rw [show r 4 + 18446744073709551448#64 = r 4 - 168#64 by bv_omega] at changes1
  have q4 : q 4 = r 4 - 136#64 := by rw [top1]; bv_omega
  have q5 : q 5 = u 5 := (kept 5 (by decide)).trans (by simp only [↓readPut])
  have q12 : q 12 = v := (kept 12 (by decide)).trans (by simp only [↓readPut]; try exact u12)
  have q13 : q 13 = u 13 := (kept 13 (by decide)).trans (by simp only [↓readPut])
  have q14 : q 14 = u 14 := (kept 14 (by decide)).trans (by simp only [↓readPut])
  have q15 : q 15 = x := (kept 15 (by decide)).trans (by simp only [↓readPut]; try exact u15)
  have both : Changes [(r 4 - 4504#64, 4440)] heap out :=
    (push.parts (List.forall_mem_singleton.mpr ⟨_, .head _, by region⟩)).trans
      (changes1.parts (List.forall_mem_singleton.mpr ⟨_, .head _, by region⟩))
  have node1 := node.quiet site both df1 (q4.trans u4.symm) fun i mem => by
    obtain rfl | rfl | rfl | rfl : i = 5 ∨ i = 12 ∨ i = 13 ∨ i = 14 := by simpa using mem
    exacts [q5, q12.trans u12.symm, q13, q14]
  obtain ⟨held1, free1, rest1, links1, chunks1, cache1, -, step1, -⟩ := id node1
  have keySlot1 : readLE out (r 4 - 120#64) 8 = x + 8#64 := (read_copied
    (changes_copy changes1 (List.forall_mem_singleton.mpr (by region)))).trans keySlot
  have tableSlot1 : readLE out (r 4 - 128#64) 8 = v + 368#64 := (read_copied
    (changes_copy changes1 (List.forall_mem_singleton.mpr (by region)))).trans tableSlot
  have countOut : readLE out (v + 400#64) 8 = BitVec.ofNat 64 s.count := cache1.count
  have few : s.count < 2 ^ 64 := by
    have := cache1.few
    simp only [CacheShape.allocated] at this
    omega
  have some : 0 < s.count := cache1.some
  have lt : s.bucketOf o < s.count := CacheShape.bucket_lt some o
  have rem : RV64.Chain.outPointHash s.k0 s.k1 o % BitVec.ofNat 64 s.count =
      BitVec.ofNat 64 (s.bucketOf o) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_umod, toNat_small (by omega), toNat_small (by omega), CacheShape.bucketOf]
  have nonzero : ¬BitVec.ofNat 64 s.count = 0#64 := fun zero =>
    absurd (ofNat_zero (by omega) zero) (by omega)
  have object1 : Owned (reads p) (writes p) 8 (v, 456) := cache1.object
  have countH : readLE heap (v + 400#64) 8 = BitVec.ofNat 64 s.count :=
    (read_copied (changes_copy both (List.forall_mem_singleton.mpr
      (by region)))).symm.trans countOut
  have nonzeroH : ¬readLE heap (v + 400#64) 8 = 0#64 := countH ▸ nonzero
  have remH : RV64.Chain.outPointHash s.k0 s.k1 o % readLE heap (v + 400#64) 8 =
      BitVec.ofNat 64 (s.bucketOf o) := countH ▸ rem
  have code2 := (linked'.frozen same1) .addCoin
  have linked2 := linked'.frozen same1
  clear code' linked' held1
  x_run code2
  refine leads_branch (fun zero => ?_) fun some' => ?_
  · have empty : ∀ e ∈ s.entries, e.key ≠ o := fun e mem => by
      obtain ⟨-, free0, rest0, links0, chunks0, cache0, -⟩ := node
      have size := cache0.size_nat
      rw [zero] at size
      have none : (s.allocated x free0 rest0 links0 chunks0).entries = [] :=
        List.length_eq_zero_iff.mp size.symm
      simp only [CacheShape.allocated] at none
      rw [none] at mem
      simp at mem
    refine .done (.inr ⟨by rfl, rfl, node1.quiet site Changes.refl (by simpa [Forward, put]
      using df1) (by rfl) (fun i mem => by
        obtain rfl | rfl | rfl | rfl : i = 5 ∨ i = 12 ∨ i = 13 ∨ i = 14 := by simpa using mem
        all_goals rfl), by x_fact, empty, by x_fact, by x_fact, tableSlot1⟩)
  · have size : ¬readLE heap (v + 416#64) 8 = 0#64 := some'
    x_run code2
    have push2 : Changes [(r 4 - 144#64, 40)] out
        (storeLE 8 (storeLE 8 (storeLE 8 out (r 4 + 18446744073709551504#64)
          (RV64.Chain.outPointHash s.k0 s.k1 o)) (r 4 + 18446744073709551496#64)
          (BitVec.ofNat 64 (s.bucketOf o))) (r 4 + 18446744073709551472#64) 6947799#64) := by
      region
    have facts2 : readLE (storeLE 8 (storeLE 8 (storeLE 8 out (r 4 + 18446744073709551504#64)
          (RV64.Chain.outPointHash s.k0 s.k1 o)) (r 4 + 18446744073709551496#64)
          (BitVec.ofNat 64 (s.bucketOf o))) (r 4 + 18446744073709551472#64) 6947799#64)
          (r 4 - 112#64) 8 = RV64.Chain.outPointHash s.k0 s.k1 o ∧
        readLE (storeLE 8 (storeLE 8 (storeLE 8 out (r 4 + 18446744073709551504#64)
          (RV64.Chain.outPointHash s.k0 s.k1 o)) (r 4 + 18446744073709551496#64)
          (BitVec.ofNat 64 (s.bucketOf o))) (r 4 + 18446744073709551472#64) 6947799#64)
          (r 4 - 120#64) 8 = BitVec.ofNat 64 (s.bucketOf o) ∧
        readLE (storeLE 8 (storeLE 8 (storeLE 8 out (r 4 + 18446744073709551504#64)
          (RV64.Chain.outPointHash s.k0 s.k1 o)) (r 4 + 18446744073709551496#64)
          (BitVec.ofNat 64 (s.bucketOf o))) (r 4 + 18446744073709551472#64) 6947799#64)
          (r 4 - 144#64) 8 = 6947799#64 ∧
        readLE (storeLE 8 (storeLE 8 (storeLE 8 out (r 4 + 18446744073709551504#64)
          (RV64.Chain.outPointHash s.k0 s.k1 o)) (r 4 + 18446744073709551496#64)
          (BitVec.ofNat 64 (s.bucketOf o))) (r 4 + 18446744073709551472#64) 6947799#64)
          (r 4 - 128#64) 8 = v + 368#64 := ⟨by x_fact, by x_fact, by x_fact, by x_fact⟩
    rw [rem]
    generalize storeLE 8 (storeLE 8 (storeLE 8 out (r 4 + 18446744073709551504#64)
      (RV64.Chain.outPointHash s.k0 s.k1 o)) (r 4 + 18446744073709551496#64)
      (BitVec.ofNat 64 (s.bucketOf o))) (r 4 + 18446744073709551472#64)
      6947799#64 = mid2 at push2 facts2 ⊢
    obtain ⟨hashSlot, bucketSlot, ret2, tableSlot'⟩ := facts2
    rw [down]
    have still2 : Frozen (user p) out mid2 := changes_frozen (p := user p) push2
      (by simpa using by region)
    have offC : ∀ f ∈ s.ranges v, Apart f (r 4 - 4504#64, 4512) := fun f mem =>
      site.off f (List.mem_append_left _ mem)
    obtain ⟨-, free2, rest2, links2, chunks2, cache2, entry2, step2, -⟩ := id node1
    obtain ⟨taken2, offH⟩ := step2.stays site.stackTaken offC
    have deep : Part (r 4 - 4504#64, 4440) (r 4 - 4504#64, 4512) := .head (by omega)
    have since : Since H [] [(r 4 - 144#64, 40)] 0 out mid2 := Since.changes (H := H) push2
      (List.forall_mem_singleton.mpr (taken_part taken2
        (show Part (r 4 - 144#64, 40) (r 4 - 4504#64, 4512) by region)))
    have cache3 := cache2.through (F := []) since.plain (List.forall_mem_singleton.mpr
      fun f mem => (offH f mem).symm.mono (by region))
    have point3 : OutPointAt (user p) (x + 8#64) o mid2 :=
      entry2.key.copied (changes_copy push2 (List.forall_mem_singleton.mpr
        (offP.mono (by region))))
    have down2 : Part (r 4 - 144#64 - 88#64, 96) (r 4 - 4504#64, 4512) := by
      rw [show r 4 - 144#64 - 88#64 = r 4 - 232#64 by bv_omega]
      region
    refine leads_after (leads_findNode (H := H) (v := v)
      (s := s.allocated x free2 rest2 links2 chunks2) (o := o) ?inner ?table ?bucket) host.keep
      fun t g2 fin top2 kept2 df2 changes2 result same2 => ?back2
    case inner =>
      refine ⟨host, held.setting.code.frozen ((still.trans same1).trans still2), ?link2, ?df2,
        ?stack2, ?top2, ?taken3, cache3, ?off2,
        ?point2, ?pointOff2⟩
      case link2 =>
        simp only [↓readPut]
        rw [ret2]
        simp only [canonical_literal, Nat.reducePow, Nat.reduceLT]
      case df2 => simpa [Forward, put] using df1
      case stack2 => simp only [↓readPut]; region
      case top2 => simp only [↓readPut]; region
      case taken3 =>
        simp only [↓readPut]
        exact taken_part (since.plain.owned (F := []) taken2 (by simp)) down2
      case off2 =>
        intro g mem
        simp only [↓readPut]
        exact (offH g mem).symm.mono down2
      case point2 => simp only [↓readPut]; exact point3
      case pointOff2 =>
        simp only [↓readPut]
        exact offP.mono down2
    case table => simp only [↓readPut]
    case bucket => simp only [↓readPut, CacheShape.allocated, CacheShape.bucketOf]
    simp only [↓readPut] at top2 changes2 ⊢
    rw [ret2]
    have entries : (s.allocated x free2 rest2 links2 chunks2).entries = s.entries := rfl
    rw [show r 4 - 144#64 - 88#64 = r 4 - 232#64 by bv_omega] at changes2
    have later : Changes [(r 4 - 232#64, 96)] mid2 fin :=
      changes2.parts (List.forall_mem_singleton.mpr ⟨_, .head _, by region⟩)
    have hashSlot2 : readLE fin (r 4 - 112#64) 8 = RV64.Chain.outPointHash s.k0 s.k1 o :=
      (read_copied (changes_copy later (List.forall_mem_singleton.mpr (by region)))).trans hashSlot
    have bucketSlot2 : readLE fin (r 4 - 120#64) 8 = BitVec.ofNat 64 (s.bucketOf o) :=
      (read_copied (changes_copy later (List.forall_mem_singleton.mpr (by region)))).trans
        bucketSlot
    have tableSlot2 : readLE fin (r 4 - 128#64) 8 = v + 368#64 :=
      (read_copied (changes_copy later (List.forall_mem_singleton.mpr (by region)))).trans
        tableSlot'
    have all : Changes [(r 4 - 4504#64, 4440)] out fin :=
      (push2.parts (List.forall_mem_singleton.mpr ⟨_, .head _, by region⟩)).trans
        (later.parts (List.forall_mem_singleton.mpr ⟨_, .head _, by region⟩))
    have q4' : t 4 = r 4 - 136#64 := by rw [top2]; bv_omega
    have node2 (w : Nat → Word) (dfw : Forward w) (w4 : w 4 = r 4 - 136#64)
        (same : Keeps [5, 12, 13, 14] w q) : StoreNode p lib H fs v s o r m x w fin :=
      node1.quiet site all dfw (w4.trans q4.symm) same
    have keep {i : Nat} (mem : i ∈ saved) : t i = q i := (kept2 i mem).trans (by
      revert mem
      simp only [saved, List.mem_cons, List.not_mem_nil, or_false]
      rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> rfl)
    have t5 := keep (i := 5) (by decide)
    have t12 := keep (i := 12) (by decide)
    have t13 := keep (i := 13) (by decide)
    have t14 := keep (i := 14) (by decide)
    have t15 := (keep (i := 15) (by decide)).trans q15
    obtain ⟨-, free3, rest3, links3, chunks3, cache4, -, -, -⟩ :=
      node2 t df2 q4' fun i mem => by
        obtain rfl | rfl | rfl | rfl : i = 5 ∨ i = 12 ∨ i = 13 ∨ i = 14 := by simpa using mem
        exacts [t5, t12, t13, t14]
    have code3 := (held.setting.code.frozen
      (((still.trans same1).trans still2).trans same2)) .addCoin
    have host' := host.null
    x_run code3
    rcases result with ⟨zero, none⟩ | ⟨xs, e, ys, order, key, front⟩
    · rw [ite_eq_left zero]
      refine .done (.inr ⟨by rfl, rfl, node2 _ (by simpa [Forward, put] using df2) (by
        simpa only [put, ite_eq_right (by decide : ¬(4 : Nat) = 10),
          ite_eq_right (by decide : ¬(4 : Nat) = 6)] using q4') (fun i mem => by
          obtain rfl | rfl | rfl | rfl : i = 5 ∨ i = 12 ∨ i = 13 ∨ i = 14 := by simpa using mem
          exacts [t5, t12, t13, t14]), by x_fact, none, by x_fact, by x_fact, tableSlot2⟩)
    · rw [entries] at order
      have order' : (s.allocated x free3 rest3 links3 chunks3).entries = xs ++ e :: ys := order
      have next := (cache4.next order').1
      have own := (cache4.front order').1
      have nodeOwn : Owned (reads p) (writes p) 8 (e.node, 120) :=
        (cache4.entries e (order' ▸ by simp)).own
      generalize frontOf v xs = a at front next own
      have live : a ≠ 0#64 := fun eq => host' (by
        have := own.read.2 0 (by omega)
        simpa [eq, reads] using this.2)
      have live' : e.node ≠ 0#64 := fun eq => host' (by
        have := nodeOwn.read.2 0 (by omega)
        simpa [eq, reads] using this.2)
      have span : RV64.Span (reads p) a 8 := own.read
      rw [front, ite_eq_right live]
      x_run code3
      rw [ite_eq_right live']
      refine .done (.inl ⟨by rfl, rfl, node2 _ (by simpa [Forward, put] using df2) (by
        simpa only [put, ite_eq_right (by decide : ¬(4 : Nat) = 3),
          ite_eq_right (by decide : ¬(4 : Nat) = 10),
          ite_eq_right (by decide : ¬(4 : Nat) = 6)] using q4') (fun i mem => by
          obtain rfl | rfl | rfl | rfl : i = 5 ∨ i = 12 ∨ i = 13 ∨ i = 14 := by simpa using mem
          exacts [t5, t12, t13, t14]), by x_fact, xs, e, ys, order, key, by x_fact⟩)

end BtcLean.Impl.ISA.X86.Chain
