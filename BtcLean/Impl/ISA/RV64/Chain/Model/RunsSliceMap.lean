import BtcLean.Impl.ISA.RV64.Chain.BtcdSliceDelete
import BtcLean.Impl.ISA.RV64.Chain.BtcdSliceGet
import BtcLean.Impl.ISA.RV64.Chain.Model.CoinMaps
import BtcLean.Impl.ISA.RV64.Chain.Model.Images

/-!
  # The assumptions about btcd's map slice can hold

  The memory has the code of the coin cache, the jumps to the runtime and a map slice with one
  empty map. The runtime calls go to the simple program for the maps. So the loops of `get` and
  `delete` run once.

  Checked claims:
  * `runs_sliceGet`: `(*mapSlice).get` returns that the slice does not have the outpoint.
  * `runs_sliceDelete`: `(*mapSlice).delete` returns, and the slice is still empty.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Go Wide

/-- The functions that the slice calls in the runtime. -/
private noncomputable def sliceServe (pc : Word) : State → State :=
  if pc = 0x1d8c8#64 then assignKey 36
  else if pc = 0x7a970#64 then smallMap
  else if pc = 0x7a9f0#64 then mapDelete
  else access_ 36

private theorem slice_maps : CoinMapLibrary (program sliceServe) coinMaps :=
  coinMapLibrary (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) rfl

private theorem slice_delete : CoinMapDelete (program sliceServe) coinMaps :=
  coinMapDelete rfl

/-- The functions of the coin cache. -/
private def cacheCodes : List BtcdCacheRV64 := [.cacheGet, .cacheGetUnlock, .cacheDelete,
  .cacheDeleteUnlock, .cacheAdd, .cacheAddAll, .cacheSpend, .cacheSpendAll, .cacheConnect,
  .cacheConnectAll, .mapDeleteJump, .cacheCountSpent]

/-- The code of the run. -/
private def sliceCodes : List CodeImage :=
  jumps.map BtcdJumpsRV64.image ++ cacheCodes.map BtcdCacheRV64.image

/-- The ranges that no function changes: the code and the bound of the stack. -/
private def fixedParts : List (Word × Array (BitVec 8)) :=
  sliceCodes.map (fun i => (i.base, i.bytes)) ++ [guard]

/-- The map slice: a free lock, one map in the array, the header of the empty map and the
array with its address. -/
private def sliceData : Array (BitVec 8) :=
  Pinned.words [0, 0x0f001028, 1, 1, 0, 0x0f001020]

private def sliceMemory : List (Word × Array (BitVec 8)) :=
  fixedParts ++ [(0x0f001000#64, sliceData)]

private def sliceRanges : List (Word × Nat) :=
  [(0x0f001000#64, 8), (0x0f001008#64, 24), (0x0f001028#64, 8), (0x0f001020#64, 8)]

private theorem fixed_fit : Fit (Pinned.sizes fixedParts) := by
  unfold Fit
  decide +kernel

private theorem slice_fit : Fit (Pinned.sizes sliceMemory) := by
  unfold Fit
  decide +kernel

private theorem text_fits : ∀ i ∈ sliceCodes,
    i.base.toNat % 2 = 0 ∧ i.base.toNat + i.bytes.size ≤ 0xa00000 := by
  decide +kernel

private theorem code_loaded {i : CodeImage} (mem : i ∈ sliceCodes) :
    Loaded access i (first sliceMemory) :=
  start_loaded slice_fit (List.mem_append_left _ (List.mem_append_left _
    (List.mem_map_of_mem (f := fun i : CodeImage => (i.base, i.bytes)) mem))) (text_fits i mem)

private theorem cache_loaded : Linked access BtcdCacheRV64.image (first sliceMemory) := fun k =>
  code_loaded (List.mem_append_right _ (List.mem_map_of_mem (by cases k <;> simp [cacheCodes])))

private theorem jump_loaded : Linked access BtcdJumpsRV64.image (first sliceMemory) := fun k =>
  code_loaded (List.mem_append_left _ (List.mem_map_of_mem (by cases k <;> simp [jumps])))

/-- The inputs are the code and the bound of the stack. The map slice can change. -/
private def sliceGiven : Given := ⟨(given fixedParts).I, first sliceMemory⟩

/-- A call can start with the map slice in `r 10`. -/
private theorem slice_ready {r : Nat → Word} (link : (r 1).toNat % 2 = 0)
    (thread : r 27 = 0x0f000000#64) (stack : r 2 = 0x28000000#64) :
    Ready (program sliceServe) sliceGiven r (first sliceMemory) [(r 2 + 8#64, 48)] sliceRanges
      (0x1000 + 128) 0 ∧ ∀ s ∈ sliceRanges, Able (program sliceServe) sliceGiven s := by
  have more (x : Word) (own : sliceGiven.I x) : (given sliceMemory).I x := by
    change sliceMemory.any (Pinned.within x) = true
    rw [sliceMemory, List.any_append]
    exact Bool.or_eq_true_iff.mpr (.inl own)
  have low : ∀ s ∈ sliceRanges, 0x0f001000 ≤ s.1.toNat ∧ s.1.toNat + s.2 ≤ 0x0f001030 := by
    decide
  have ready := start_ready (serve := sliceServe) (r := r) (rs := [(r 2 + 8#64, 48)])
    (l := sliceRanges) (depth := 0x1000 + 128) (cost := 0) slice_fit
    (List.mem_append_left _ (List.mem_append_right _ (.head _))) link thread
    (by rw [stack]; decide) (by rw [stack]; decide)
    (fun s mem => Nat.le_trans (low s mem).2 (by decide)) (List.pairwise_singleton _ _)
    (Nat.zero_le _)
  have able : ∀ s ∈ sliceRanges, Able (program sliceServe) sliceGiven s := by
    intro s mem x hit
    have := low s mem
    have hit : (x - s.1).toNat < s.2 := hit
    have bounds : 0x0f001000 ≤ x.toNat ∧ x.toNat < 0x0f001030 := by bv_omega
    refine ⟨bounds.1, fun own => ?_, fun own => ?_⟩
    · have own : (x - counter).toNat < 8 := own
      bv_omega
    · obtain ⟨t, part, at_⟩ := List.any_eq_true.mp own
      have at_ := of_decide_eq_true at_
      have apart : ∀ t ∈ fixedParts, t.1.toNat + t.2.size ≤ 0x0f001000 := by decide +kernel
      have := apart t part
      omega
  refine ⟨?_, able⟩
  exact {
    link := ready.link
    thread := ready.thread
    world := { ready.world with
      still := fun _ _ => rfl
      live := fun x own => ready.world.live x (more x own)
      plain := fun x own => ready.world.plain x (more x own)
      off := fun x own => ready.world.off x (more x own)
      guard_in := (start_constant (t := guard) fixed_fit
        (List.mem_append_right _ (.head _))).1 }
    stack := { ready.stack with }
    able := fun s mem x hit =>
      have all := ready.able s mem x hit
      ⟨all.1, all.2.1, fun own => all.2.2 (more x own)⟩
    held := ready.held
    shown := ready.shown
    separate := ready.separate
    room := ready.room }

/-- The memory holds the map slice with one empty map. -/
private theorem slice_holds :
    (sliceView access coinMaps).holds (first sliceMemory) 0x0f001000#64 sliceRanges
      (fun _ => none) 0 := by
  have header : readLE (first sliceMemory) 0x0f001020#64 8 = 0#64 := by decide +kernel
  have array : readLE (first sliceMemory) 0x0f001008#64 8 = 0x0f001028#64 := by decide +kernel
  have count : readLE (first sliceMemory) 0x0f001010#64 8 = 1#64 := by decide +kernel
  have cell : readLE (first sliceMemory) 0x0f001028#64 8 = 0x0f001020#64 := by decide +kernel
  have lock : readLE (first sliceMemory) 0x0f001000#64 4 = 0#64 := by decide +kernel
  have empty : assoc 36 (first sliceMemory) 0x0f001020#64 [(0x0f001020#64, 8)] (fun _ => none) 0 :=
    ⟨⟨_, .head _, by region⟩, [], header, .nil, le_rfl, rfl⟩
  have shown {n : Word} {k : Nat} (aligned : n.toNat % 8 = 0) (ends : n.toNat + k ≤ 2 ^ 64) :
      Shown access.readable 8 (n, k) := ⟨aligned, ends, fun _ _ => trivial⟩
  refine ⟨0x0f001028#64, [(0x0f001020#64, [(0x0f001020#64, 8)], fun _ => none)], ?_, rfl⟩
  refine
    { lock := .head _
      owned := ⟨shown (by decide) (by decide), ⟨by decide, fun i lt => ?write⟩⟩
      head := .tail _ (.head _)
      seen := shown (by decide) (by decide)
      past := by region
      array := array
      count := count
      few := by decide
      cells := .tail _ (.tail _ (.head _))
      shown := shown (by decide) (by decide)
      off := show Apart (0x0f001000#64, 8) (0x0f001028#64, 8) by region
      links := fun i h => ?links
      each := List.forall_mem_singleton.mpr empty
      among := List.forall_mem_singleton.mpr (List.forall_mem_singleton.mpr
        (.tail _ (.tail _ (.tail _ (.head _)))))
      clear := List.forall_mem_singleton.mpr (List.forall_mem_singleton.mpr (by region))
      beside := List.forall_mem_singleton.mpr (List.forall_mem_singleton.mpr
        (show Apart (0x0f001020#64, 8) (0x0f001008#64, 24) ∧
          Apart (0x0f001020#64, 8) (0x0f001028#64, 8) from ⟨by region, by region⟩))
      separate := List.pairwise_singleton _ _
      unlocked := lock }
  case write =>
    change 0x0f001000 ≤ (0x0f001000#64 + BitVec.ofNat 64 i).toNat
    bv_omega
  case links =>
    obtain rfl : i = 0 := Nat.lt_one_iff.mp h
    exact cell

/-- The registers of a call with the map slice. The stack pointer is `0x28000000`. -/
private def sliceRegs (k : Nat) : Word :=
  if k = 2 then 0x28000000#64 else if k = 10 then 0x0f001000#64
  else if k = 27 then 0x0f000000#64 else 0#64

private theorem spill : Owned access.readable access.writable 8 (sliceRegs 2 + 8#64, 48) :=
  ⟨⟨by decide, by decide, fun _ _ => trivial⟩, ⟨by decide, fun i lt => by
    change 0x0f001000 ≤ (0x28000008#64 + BitVec.ofNat 64 i).toNat
    bv_omega⟩⟩

/-- `(*mapSlice).get` returns, and the slice does not have the outpoint. So the assumptions of
`leads_sliceGet` can hold. -/
theorem runs_sliceGet : ∃ (G : Program) (r : Nat → Word) (m : Memory),
    Leads G.p G.lib ⟨btcdRV64CacheGetBase, r, m⟩
      (Returned G ⟨btcdRV64CacheGetBase, r, m⟩ ([(r 2 + 8#64, 48)] ++ sliceRanges) 0 fun q _ =>
        q 10 = 0#64 ∧ q 11 = 0#64) := by
  obtain ⟨ready, able⟩ := slice_ready (r := sliceRegs) (by decide) (by decide) (by decide)
  refine ⟨program sliceServe, sliceRegs, first sliceMemory,
    (leads_sliceGet (S := sliceGiven) (r := sliceRegs) slice_maps cache_loaded jump_loaded
      slice_holds able spill ready).mono fun t done => done.imp fun q _ out => ?_⟩
  exact ⟨out.2.1, out.2.2⟩

/-- `(*mapSlice).delete` returns, and the slice is still empty. So the assumptions of
`leads_sliceDelete` can hold. -/
theorem runs_sliceDelete : ∃ (G : Program) (r : Nat → Word) (m : Memory),
    Leads G.p G.lib ⟨btcdRV64CacheDeleteBase, r, m⟩
      (Returned G ⟨btcdRV64CacheDeleteBase, r, m⟩ ([(r 2 + 8#64, 48)] ++ sliceRanges) 0
        fun _ heap => ∃ ms, (sliceView G.p coinMaps).holds heap (r 10) ms (fun _ => none) 0) := by
  obtain ⟨ready, able⟩ := slice_ready (r := sliceRegs) (by decide) (by decide) (by decide)
  refine ⟨program sliceServe, sliceRegs, first sliceMemory,
    (leads_sliceDelete (S := sliceGiven) (r := sliceRegs) slice_delete
      slice_maps.toCoinMapRules cache_loaded jump_loaded slice_holds able spill ready).mono
      fun t done => done.imp fun _ _ out => ?_⟩
  obtain ⟨ms, -, holds⟩ := out
  have empty : Function.update (fun _ : List (BitVec 8) => (none : Option Word))
      (keyAt (first sliceMemory) (sliceRegs 2 + 8#64) 36) none = fun _ => none :=
    Function.update_eq_self _ _
  rw [empty] at holds
  exact ⟨ms, holds⟩

end BtcLean.Impl.ISA.RV64.Chain.Model
