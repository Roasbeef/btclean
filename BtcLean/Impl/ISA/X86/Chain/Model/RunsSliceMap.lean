import BtcLean.Impl.ISA.X86.Chain.BtcdSliceDelete
import BtcLean.Impl.ISA.X86.Chain.BtcdSliceGet
import BtcLean.Impl.ISA.X86.Chain.Go.Weaken
import BtcLean.Impl.ISA.X86.Chain.Model.CoinMaps
import BtcLean.Impl.ISA.X86.Chain.Model.Start

/-!
  # The assumptions about btcd's map slice can hold on x86-64

  The memory has the code of the coin cache and a map slice with one empty map. The calls of
  the runtime go to the simple program for the maps. So the loops of `get` and `delete` run
  once.

  Checked claims:
  * `runs_sliceGet`: `(*mapSlice).get` returns that the slice does not have the outpoint.
  * `runs_sliceDelete`: `(*mapSlice).delete` returns, and the slice is still empty.
-/

namespace BtcLean.Impl.ISA.X86.Chain.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Chain.Model (Fit access first given guard)
open BtcLean.Impl.ISA.RV64.Go (Able Given keyAt sliceView)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Go Wide

/-- The functions that the slice calls in the runtime. -/
private noncomputable def sliceServe (pc : Word) : State → State :=
  if pc = 0x411440#64 then keyAssign 36
  else if pc = 0x486940#64 then smallMap
  else if pc = 0x4869e0#64 then keyDelete 36
  else keyFind 36

private theorem slice_maps : CoinMapLibrary (program sliceServe) coinMaps :=
  coinMapLibrary (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) rfl

private theorem slice_delete : CoinMapDelete (program sliceServe) coinMaps :=
  coinMapDelete fun _ _ => rfl

/-- The functions of the coin cache. -/
private def cacheCodes : List BtcdCacheAMD64 := [.cacheGet, .cacheGetUnlock, .cacheDelete,
  .cacheDeleteUnlock, .cacheAdd, .cacheAddAll, .cacheSpend, .cacheSpendAll, .cacheConnect,
  .cacheConnectAll, .cacheCountSpent]

/-- The code of the run. -/
private def sliceCodes : List CodeImage := cacheCodes.map BtcdCacheAMD64.image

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

private theorem text_fits : ∀ i ∈ sliceCodes, i.base.toNat + i.bytes.size ≤ 0xa00000 := by
  decide +kernel

private theorem cache_loaded : Linked access BtcdCacheAMD64.image (first sliceMemory) := fun k => by
  have mem : BtcdCacheAMD64.image k ∈ sliceCodes :=
    List.mem_map_of_mem (by cases k <;> simp [cacheCodes])
  exact start_loaded slice_fit (List.mem_append_left _ (List.mem_append_left _
    (List.mem_map_of_mem (f := fun i : CodeImage => (i.base, i.bytes)) mem))) (text_fits _ mem)

/-- The inputs are the code and the bound of the stack. The map slice can change. -/
private def sliceGiven : Given := ⟨(given fixedParts).I, first sliceMemory⟩

/-- The registers of a call with the map slice. The stack pointer is `0x28000000`. -/
private def sliceRegs (k : Nat) : Word :=
  if k = 4 then 0x28000000#64 else if k = 0 then 0x0f001000#64
  else if k = 14 then 0x0f000000#64 else 0#64

/-- A call can start with the map slice in RAX. -/
private theorem slice_ready :
    Ready (program sliceServe) sliceGiven sliceRegs (first sliceMemory)
      [(sliceRegs 4 + 8#64, 48)] sliceRanges (0x1000 + 160) 0 ∧
      ∀ s ∈ sliceRanges, Able (program sliceServe).base sliceGiven s := by
  have more (x : Word) (own : sliceGiven.I x) : (given sliceMemory).I x := by
    change sliceMemory.any (Pinned.within x) = true
    rw [sliceMemory, List.any_append]
    exact Bool.or_eq_true_iff.mpr (.inl own)
  have low : ∀ s ∈ sliceRanges, 0x0f001000 ≤ s.1.toNat ∧ s.1.toNat + s.2 ≤ 0x0f001030 := by
    decide
  have ready := start_ready (serve := sliceServe) (r := sliceRegs)
    (rs := [(sliceRegs 4 + 8#64, 48)]) (l := sliceRanges) (depth := 0x1000 + 160) (cost := 0)
    slice_fit (List.mem_append_left _ (List.mem_append_right _ (.head _))) (by decide)
    (by decide) (by decide) (by decide)
    (fun s mem x hit => by
      obtain rfl := List.mem_singleton.mp mem
      have hit : (x - (sliceRegs 4 + 8#64)).toNat < 48 := hit
      have top : sliceRegs 4 = 0x28000000#64 := rfl
      rw [top] at hit ⊢
      left
      bv_omega)
    (fun s mem => Nat.le_trans (low s mem).2 (by decide))
    ⟨fun t mem x one two => by
      have := low t mem
      have one : (x - 0x28000008#64).toNat < 48 := one
      have two : (x - t.1).toNat < t.2 := two
      bv_omega, trivial⟩ (Nat.zero_le _)
  have able : ∀ s ∈ sliceRanges, Able (program sliceServe).base sliceGiven s := by
    intro s mem x hit
    have := low s mem
    have hit : (x - s.1).toNat < s.2 := hit
    have bounds : 0x0f001000 ≤ x.toNat ∧ x.toNat < 0x0f001030 := by bv_omega
    refine ⟨⟨show x.toNat < 2 ^ 47 by omega, bounds.1⟩, fun own => ?_, fun own => ?_⟩
    · have own : (x - RV64.Chain.Model.counter).toNat < 8 := own
      bv_omega
    · obtain ⟨t, part, at_⟩ := List.any_eq_true.mp own
      have at_ := of_decide_eq_true at_
      have apart : ∀ t ∈ fixedParts, t.1.toNat + t.2.size ≤ 0x0f001000 := by decide +kernel
      have := apart t part
      omega
  refine ⟨?_, able⟩
  exact {
    link := ready.link
    high := ready.high
    clear := ready.clear
    forward := ready.forward
    zero := ready.zero
    thread := ready.thread
    world := { ready.world with
      still := fun _ _ => rfl
      live := fun x own => ready.world.live x (more x own)
      plain := fun x own => ready.world.plain x (more x own)
      off := fun x own => ready.world.off x (more x own)
      guard_in := (RV64.Chain.Model.start_constant (t := guard) fixed_fit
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
    (sliceView (program sliceServe).base.p coinMaps).holds (first sliceMemory) 0x0f001000#64
      sliceRanges (fun _ => none) 0 := by
  have header : readLE (first sliceMemory) 0x0f001020#64 8 = 0#64 := by decide +kernel
  have array : readLE (first sliceMemory) 0x0f001008#64 8 = 0x0f001028#64 := by decide +kernel
  have count : readLE (first sliceMemory) 0x0f001010#64 8 = 1#64 := by decide +kernel
  have cell : readLE (first sliceMemory) 0x0f001028#64 8 = 0x0f001020#64 := by decide +kernel
  have lock : readLE (first sliceMemory) 0x0f001000#64 4 = 0#64 := by decide +kernel
  have small : Low (0x0f001020#64, 8) := fun x hit => by
    have hit : (x - 0x0f001020#64).toNat < 8 := hit
    change x.toNat < 2 ^ 47
    bv_omega
  have empty : coinMaps.holds (first sliceMemory) 0x0f001020#64 [(0x0f001020#64, 8)]
      (fun _ => none) 0 :=
    ⟨⟨⟨_, .head _, by region⟩, [], header, .nil, le_rfl, rfl⟩,
      List.forall_mem_singleton.mpr small⟩
  have shown {n : Word} {k : Nat} (aligned : n.toNat % 8 = 0) (ends : n.toNat + k ≤ 2 ^ 47) :
      Shown (reads access) 8 (n, k) :=
    ⟨aligned, le_trans ends (by decide), fun i lt => ⟨show (n + BitVec.ofNat 64 i).toNat < 2 ^ 47 by
      dsimp only at lt
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega, trivial⟩⟩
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
    dsimp only at lt
    refine ⟨show (0x0f001000#64 + BitVec.ofNat 64 i).toNat < 2 ^ 47 by bv_omega, ?_⟩
    change 0x0f001000 ≤ (0x0f001000#64 + BitVec.ofNat 64 i).toNat
    bv_omega
  case links =>
    obtain rfl : i = 0 := Nat.lt_one_iff.mp h
    exact cell

private theorem spill :
    Owned (reads access) (writes access) 8 (sliceRegs 4 + 8#64, 48) := by
  have top : sliceRegs 4 + 8#64 = 0x28000008#64 := rfl
  rw [top]
  have inside (i : Nat) (lt : i < 48) : (0x28000008#64 + BitVec.ofNat 64 i).toNat < 2 ^ 47 ∧
      0x0f001000 ≤ (0x28000008#64 + BitVec.ofNat 64 i).toNat := by
    constructor <;> bv_omega
  exact ⟨⟨by decide, by decide, fun i lt => ⟨(inside i lt).1, trivial⟩⟩,
    ⟨by decide, fun i lt => ⟨(inside i lt).1, (inside i lt).2⟩⟩⟩

private theorem past : ∀ s ∈ sliceRanges, Away s [(sliceRegs 4, 8)] := by
  have top : sliceRegs 4 = 0x28000000#64 := rfl
  rw [top, sliceRanges]
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> region

/-- `(*mapSlice).get` returns, and the slice does not have the outpoint. So the assumptions of
`leads_sliceGet` can hold. -/
theorem runs_sliceGet (f : Flags) (fs : Word) : ∃ (G : Program) (r : Nat → Word) (m : Memory),
    Leads G.p G.lib ⟨btcdAMD64CacheGetBase, r, f, m, fs⟩
      (Returned G ⟨btcdAMD64CacheGetBase, r, f, m, fs⟩ ([(r 4 + 8#64, 48)] ++ sliceRanges) 0
        fun q _ => q 0 = 0#64 ∧ q 3 = 0#64) := by
  obtain ⟨ready, able⟩ := slice_ready
  refine ⟨program sliceServe, sliceRegs, first sliceMemory,
    (leads_sliceGet (S := sliceGiven) (r := sliceRegs) slice_maps cache_loaded slice_holds able
      spill past ready).mono fun t done => done.imp fun q _ out => ?_⟩
  exact ⟨out.2.1, out.2.2⟩

/-- `(*mapSlice).delete` returns, and the slice is still empty. So the assumptions of
`leads_sliceDelete` can hold. -/
theorem runs_sliceDelete (f : Flags) (fs : Word) :
    ∃ (G : Program) (r : Nat → Word) (m : Memory),
    Leads G.p G.lib ⟨btcdAMD64CacheDeleteBase, r, f, m, fs⟩
      (Returned G ⟨btcdAMD64CacheDeleteBase, r, f, m, fs⟩ ([(r 4 + 8#64, 48)] ++ sliceRanges) 0
        fun _ heap =>
          ∃ ms, (sliceView G.base.p coinMaps).holds heap (r 0) ms (fun _ => none) 0) := by
  obtain ⟨ready, able⟩ := slice_ready
  refine ⟨program sliceServe, sliceRegs, first sliceMemory,
    (leads_sliceDelete (S := sliceGiven) (r := sliceRegs) slice_delete
      slice_maps.toCoinMapRules cache_loaded slice_holds able spill past ready).mono
      fun t done => done.imp fun _ _ out => ?_⟩
  obtain ⟨ms, -, holds⟩ := out
  have empty : Function.update (fun _ : List (BitVec 8) => (none : Option Word))
      (keyAt (first sliceMemory) (sliceRegs 4 + 8#64) 36) none = fun _ => none :=
    Function.update_eq_self _ _
  rw [empty] at holds
  exact ⟨ms, holds⟩

end BtcLean.Impl.ISA.X86.Chain.Model
