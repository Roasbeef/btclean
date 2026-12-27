import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.RehashNodes.Start
import BtcLean.Impl.ISA.RV64.WideFixed
import BtcLean.Impl.ISA.X86.Chain.Coins.Table.AllocateBuckets
import BtcLean.Impl.ISA.X86.Chain.Coins.Table.RehashNodes.Relinking
import BtcLean.Impl.ISA.X86.Chain.Reached

/-!
# The start of the function that enlarges the table of a coin cache on x86-64

Checked claims:

* `rehashStart`: the function has a new array of empty buckets, and no entry is in it.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (CacheAt CacheShape Chained Entry Origin Since arrayCost
  bucketWord changes_copy changes_frozen copy_head copy_slice copy_trans fixed_copy keeps_copy
  one_frozen one_since poolIdle table_slice taken_part workOf)
open BtcLean.Impl.ISA.RV64.Wide (Frozen)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {v fs : Word} {s : CacheShape}
  {n : Nat} {name : Word → OutPoint} {r : Nat → Word} {m : Memory} {g : Flags}

/-- What the entry of the function has stored: the six registers of the caller, the guard and the
return address of the call. -/
private structure RehashPushed (fs : Word) (r : Nat → Word) (m mid : Memory) : Prop where
  s15 : readLE mid (r 4 - 8#64) 8 = r 15
  s14 : readLE mid (r 4 - 16#64) 8 = r 14
  s13 : readLE mid (r 4 - 24#64) 8 = r 13
  s12 : readLE mid (r 4 - 32#64) 8 = r 12
  s5 : readLE mid (r 4 - 40#64) 8 = r 5
  s3 : readLE mid (r 4 - 48#64) 8 = r 3
  sg : readLE mid (r 4 - 64#64) 8 = readLE mid (fs + 40#64) 8
  ret : readLE mid (r 4 - 96#64) 8 = 6957150#64

set_option maxRecDepth 65536 in
/-- The function has the new array. -/
theorem rehashStart (site : CacheRehashSite p lib H v s n fs r m) :
    Leads p lib ⟨coreAMD64RehashNodesBase, r, g, m, fs⟩
      (Reached (if s.entries = [] then coreAMD64RehashNodesBase + 162#64
        else coreAMD64RehashNodesBase + 102#64) fs fun u heap =>
        (∃ b, Relinking p lib H fs v s b n name r m [] s.entries u heap) ∧
          u 15 = s.nodes.headD 0#64) := by
  obtain ⟨setting, link, df, stack, top, stackTaken, cache, off, table, count, many, few, room⟩ :=
    id site
  have other : ¬BitVec.ofNat 64 n = 1#64 := fun eq => by
    have := congrArg BitVec.toNat eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega)] at this
    simp at this
    omega
  have object : Owned (reads p) (writes p) 8 (v, 456) := cache.object
  have keep := setting.host.keep
  have guard := setting.host.guard
  have guardFixed := setting.host.guardFixed
  have code' := setting.code .rehashNodes
  x_run code' 62
  rw [ite_eq_right other]
  x_run code' 62
  refine leads_pause (known := fun mid => Changes [(r 4 - 96#64, 96)] m mid ∧
    RehashPushed fs r m mid) ⟨by region, by constructor <;> x_fact⟩ ?_
  rintro mid ⟨push, saved⟩
  have low : Part (r 4 - 96#64, 96) (r 4 - 4248#64, 4256) := by region
  have pushed : Frozen (user p) m mid := changes_frozen (p := user p) push
    (by simpa using by region)
  have since0 := one_since (H := H) push (taken_part stackTaken low)
  have cache0 : CacheAt (user p) H v s mid := cache.through (F := []) since0.plain (by
    simpa using fun a k mem => (off (a, k) mem).mono low)
  have setting0 := site.setting.frozen pushed
  have ret := saved.ret
  refine leads_handed (leads_allocateBuckets (site.arraySite (mid := _) setting0 since0 cache0
    ?link ?df ?top ?pool ?count)) keep fun q g1 heap top1 kept1 forward keeps grant still => ?back
  case link => x_side
  case df => x_fact
  case top => simp only [↓readPut]; bv_omega
  case pool => simp only [↓readPut]
  case count => simp only [↓readPut]
  have low' : Part (r 4 - 4248#64, 4152) (r 4 - 4248#64, 4256) := by region
  simp only [↓readPut] at top1 keeps
  rw [show r 4 + 18446744073709551520#64 - 4152#64 = r 4 - 4248#64 by bv_omega] at keeps
  rw [show readLE mid (_ : Word) 8 = 6957150#64 by
    simp only [↓readPut]
    rw [show r 4 + 18446744073709551520#64 = r 4 - 96#64 by bv_omega]
    exact ret]
  have q4 : q 4 = r 4 - 88#64 := by rw [top1]; bv_omega
  have q3 : q 3 = v + 368#64 := (kept1 3 (by decide)).trans (by x_fact)
  have q5 : q 5 = BitVec.ofNat 64 n := (kept1 5 (by decide)).trans (by x_fact)
  obtain ⟨b, q0⟩ : ∃ b, q 0 = b := ⟨_, rfl⟩
  rw [q0] at grant
  obtain ⟨holds, zeros, step⟩ := grant
  replace holds := holds.before since0
  replace step : Since H [] ((r 4 - 4248#64, 4152) :: poolIdle s.pool s.free s.rest s.links)
      (arrayCost n) mid heap := by
    simp only [↓readPut] at step
    rwa [show r 4 + 18446744073709551520#64 - 4152#64 = r 4 - 4248#64 by bv_omega] at step
  have origin : Origin H s m (b, 8 * n) := holds.2.2.1
  have zone := cache.zone holds.1 origin (Nat.lt_of_lt_of_le Nat.zero_lt_two many) few
    fun zero => site.setting.host.null zero.2
  have front : Part (v + 408#64, 8) (v, 456) := by region
  have objectOff : Apart (r 4 - 4248#64, 4256) (v, 456) := off _ (.head _)
  have list (y : Word) (mem : y ∈ s.nodes) : Copy mid heap y y 8 := by
    obtain ⟨e, at_, rfl⟩ := List.mem_map.mp mem
    have node := cache0.entries e at_
    have head : Part (e.node, 8) (e.node, 120) := .head (by omega)
    refine step.copy (taken_part node.taken head) (List.forall_mem_cons.mpr ⟨?_, fun w mem => ?_⟩)
    · exact ((cache.node_off at_ off).mono low').mono_right head
    · exact ((cache0.pooled.idle mem).2.1 _ (CacheShape.entry_cell at_)).symm.mono_right head
  have chain : readLE heap (v + 408#64) 8 = s.nodes.headD 0#64 ∧
      ∀ x xs, s.entries = x :: xs → Chained heap x.node (xs.map Entry.node) := by
    obtain ⟨_, row, -⟩ := cache0.row
    have words : Copy mid heap (v + 408#64) (v + 408#64) 8 := by
      refine step.copy (taken_part cache0.taken front)
        (List.forall_mem_cons.mpr ⟨?_, fun w mem => ?_⟩)
      · exact (objectOff.mono low').mono_right front
      · exact (cache0.idle_off mem).2.symm.mono_right (table_slice (o := 408) (by omega))
    have chain := row.chain.copied words list
    refine ⟨?_, fun x xs eq => ?_⟩
    · cases eq : s.nodes with
      | nil => rw [eq] at chain; exact chain
      | cons y ys => rw [eq] at chain; exact chain.1
    · rw [CacheShape.nodes, eq] at chain
      exact chain.2
  obtain ⟨first, links⟩ := chain
  have setting1 := setting0.frozen still
  have code' := setting1.code .rehashNodes
  have keep1 := setting1.host.keep
  x_run code' 102 162
  have goes : (if s.nodes.headD 0#64 = 0#64 then coreAMD64RehashNodesBase + 162#64
      else coreAMD64RehashNodesBase + 102#64) =
      if s.entries = [] then coreAMD64RehashNodesBase + 162#64
        else coreAMD64RehashNodesBase + 102#64 := by
    cases eq : s.entries with
    | nil => rw [CacheShape.nodes, eq]; rfl
    | cons y ys =>
      rw [CacheShape.nodes, eq]
      have live := zone.live y.node (.tail _ (List.mem_map_of_mem (eq ▸ .head _)))
      exact (ite_eq_right live).trans (ite_eq_right (List.cons_ne_nil _ _)).symm
  refine leads_pause (known := fun out => Changes [(r 4 - 88#64, 16), (v + 408#64, 8)] heap out ∧
    readLE out (r 4 - 88#64) 8 = v + 408#64 ∧ readLE out (r 4 - 80#64) 8 = v + 440#64 ∧
    readLE out (v + 408#64) 8 = 0#64) ⟨by region, by x_fact, by x_fact, by x_fact⟩ ?_
  rintro out ⟨changes, head, single, none⟩
  have part16 : Part (r 4 - 88#64, 16) (r 4 - 4248#64, 4256) := by region
  have work := cache.work_taken _ (.head _)
  have samePush := changes_frozen (p := user p) changes (List.forall_mem_cons.mpr
    ⟨show RV64.Span (writes p) (r 4 - 88#64) 16 by region, List.forall_mem_singleton.mpr
      (show RV64.Span (writes p) (v + 408#64) 8 by region)⟩)
  have owned : ∀ q ∈ [(r 4 - 88#64, 16), (v + 408#64, 8)], H.Owned heap q.1 q.2 := by
    refine List.forall_mem_cons.mpr ⟨?_, List.forall_mem_singleton.mpr ?_⟩
    · exact step.owned (since0.owned (taken_part stackTaken part16))
    · exact step.owned (since0.owned work)
  have store := Since.changes (H := H) changes owned
  have total : Since H [] ((r 4 - 4248#64, 4248) :: workOf v s) (arrayCost n) m out := by
    have first := since0.parts (T := (r 4 - 4248#64, 4248) :: workOf v s)
      (List.forall_mem_singleton.mpr ⟨_, .head _, by region⟩)
    have second := first.trans step (by simp) (List.forall_mem_cons.mpr
      ⟨.inl ⟨_, .head _, by region⟩, fun w mem =>
        .inl ⟨w, .tail _ (.tail _ (List.mem_append_left _ mem)), .refl⟩⟩)
    have third := second.trans store (by simp) (List.forall_mem_cons.mpr
      ⟨.inl ⟨_, .head _, by region⟩, List.forall_mem_singleton.mpr
        (.inl ⟨_, .tail _ (.head _), .refl⟩)⟩)
    simpa using third
  have high : Part (r 4 - 64#64, 72) (r 4 - 4248#64, 4256) := by region
  have copied : Copy mid out (r 4 - 64#64) (r 4 - 64#64) 72 := by
    have own := since0.owned (taken_part stackTaken high)
    refine copy_trans (changes_copy changes (List.forall_mem_cons.mpr ⟨by region,
      List.forall_mem_singleton.mpr ?_⟩))
      (step.copy own (List.forall_mem_cons.mpr ⟨by region, fun w mem => ?_⟩))
    · exact (objectOff.mono high).symm.mono front
    · exact (site.work_off w (.tail _ (List.mem_append_left _ mem))).mono_right high
  have slot (k : Nat) (a : Word) (eq : r 4 - 64#64 + BitVec.ofNat 64 k = a) (fit : k + 8 ≤ 72) :
      readLE out a 8 = readLE mid a 8 :=
    eq ▸ read_copied (copy_slice copied (o := k) (k := 8) fit)
  have same := still.trans samePush
  have setting2 := setting0.frozen same
  have sg : readLE out (r 4 - 64#64) 8 = readLE out (fs + 40#64) 8 :=
    ((slot 0 _ (by simp) (by omega)).trans saved.sg).trans
      (read_copied (fixed_copy (p := user p) same site.setting.host.guardFixed)).symm
  have back : readLE out (r 4) 8 = readLE m (r 4) 8 :=
    (slot 64 (r 4) (by bv_omega) (by omega)).trans (read_copied (changes_copy push
      (List.forall_mem_singleton.mpr (by region))))
  have holds' := holds.through cache.pooled store (List.forall_mem_cons.mpr
    ⟨.inr (.inr ⟨taken_part stackTaken part16, fun f mem => (site.pool_off f mem).mono part16⟩),
      List.forall_mem_singleton.mpr (.inr (.inr ⟨work, fun f mem =>
        (cache.pool_off f mem).mono (table_slice (o := 408) (by omega))⟩))⟩)
  have zeros' : ∀ i < n, bucketWord out b i = 0#64 := fun i lt => by
    refine (zone.word_kept changes lt (List.forall_mem_cons.mpr
      ⟨.inr (.inr ?_), List.forall_mem_singleton.mpr (.inl ⟨_, .head _, rfl⟩)⟩)).trans
      (zeros i lt)
    exact ((origin.apart (q := (r 4 - 4248#64, 4256)) stackTaken fun w mem =>
      site.work_off w (.tail _ (List.mem_append_left _ mem))).symm.mono part16)
  have links' (x : Entry) (xs : List Entry) (eq : s.entries = x :: xs) :
      Chained out x.node (xs.map Entry.node) := by
    refine (links x xs eq).same fun y mem => ?_
    have inside : y ∈ s.nodes := by rw [CacheShape.nodes, eq]; exact mem
    refine zone.link_kept changes (.tail _ inside) (List.forall_mem_cons.mpr
      ⟨.inr (.inr ?_), List.forall_mem_singleton.mpr
        (.inl ⟨_, .head _, fun eq => ?_, rfl⟩)⟩)
    · obtain ⟨e, at_, rfl⟩ := List.mem_map.mp inside
      exact (site.work_off _ (.tail _ (List.mem_append_right _
        (List.mem_map.mpr ⟨e, at_, rfl⟩)))).symm.mono part16
    · exact (List.nodup_cons.mp zone.once).1 (eq ▸ inside)
  refine .done ⟨goes, rfl, ⟨b, ⟨setting2, by x_fact, by x_fact, by have := forward; x_fact, back,
    (slot 56 _ (by bv_omega) (by omega)).trans saved.s15,
    (slot 48 _ (by bv_omega) (by omega)).trans saved.s14,
    (slot 40 _ (by bv_omega) (by omega)).trans saved.s13,
    (slot 32 _ (by bv_omega) (by omega)).trans saved.s12,
    (slot 24 _ (by bv_omega) (by omega)).trans saved.s5,
    (slot 16 _ (by bv_omega) (by omega)).trans saved.s3, sg, head, single, total⟩,
    holds', .refl _, .nil none zeros', links', by simp, by x_fact, by x_fact⟩, by x_fact⟩

end BtcLean.Impl.ISA.X86.Chain
