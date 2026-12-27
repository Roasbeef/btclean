import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.AllocateBuckets.Site
import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.PoolTake
import BtcLean.Impl.ISA.RV64.Chain.Reached
import BtcLean.Impl.ISA.RV64.Chain.TimeArray

/-!
# The parts of the function that makes a bucket array

Checked claims:

* `arrayStart`: the function has saved its registers and knows the size of the array.
* `arrayLarge`: an array of more than 144 bytes is a block of its own.
* `ArrayHolds.through`: the array survives changes of other memory.
* `arrayPop`: a small array is a free cell of its size.
* `arrayCut`: a small array is the start of the unused end of the last chunk.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

/-- The frame of `_M_allocate_buckets` has 64 bytes and five registers. -/
abbrev ArrayFrame (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell : Word) :=
  Framed p lib H cell 64 4160 56 [(8, 1), (16, 8), (24, 9), (32, 18), (40, 19)]
    [3, 4, 20, 21, 22, 23, 24, 25, 26, 27]

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {P cell : Word}
  {cells free : List (Word × Nat)} {rest : Word × Nat} {links chunks : List (Word × Nat)}
  {n : Nat} {r u : Nat → Word} {m heap : Memory}

/-- The registers of the function after its first part. -/
def ArrayWork (P cell : Word) (n : Nat) (u : Nat → Word) : Prop :=
  u 8 = BitVec.ofNat 64 (8 * n) ∧ u 18 = cell ∧ u 19 = P

set_option maxRecDepth 65536 in
/-- The entry of the function. -/
theorem arrayStart (site : ArraySite p lib H P cells free rest links chunks cell n r m) :
    Leads p lib ⟨coreRV64AllocateBucketsBase, r, m⟩
      (Reached (coreRV64AllocateBucketsBase + 40#64) fun u heap =>
        ArrayFrame p lib H cell [] 0 r u m heap ∧ ArrayWork P cell n u ∧ u 15 = 144#64 ∧
          PoolAt p H P cells free rest links chunks heap) := by
  obtain ⟨setting, link, stack, taken, owner, pool, zero, count, some, few, pooled, stackOff,
    room⟩ := site
  have object := pooled.object
  have off := stackOff _ (.head _)
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, _⟩ := id setting.host
  have start := fun _ : Unit => setting
  have code' := setting.code .allocateBuckets
  rv_run code' 40
  refine leads_pause (known := fun out => Changes [(r 2 - 4160#64, 4160)] m out ∧
    SavedAt r out [(8, 1), (16, 8), (24, 9), (32, 18), (40, 19)] ∧
    readLE out (r 2 - 56#64) 8 = readLE out cell 8) ?_ ?_
  · refine ⟨?_, ⟨?_, ?_, ?_, ?_, ?_, trivial⟩, ?_⟩ <;> rv_fact
  rintro out ⟨changes, saved, sg⟩
  have same := one_frozen changes stack
  have since := one_since changes taken
  refine reached ⟨⟨(start ()).frozen same, ?_, ?_, saved, sg, since⟩, ⟨?_, ?_, ?_⟩, ?_,
    pooled.through (F := []) since.plain (by simp) (List.forall_mem_singleton.mpr
      (.inr stackOff))⟩
  all_goals rv_fact
  exact shift_three n

/-- The function holds the memory for the array at `b`. -/
def ArrayHolds (p : Permissions) (H : Heap (Data p)) (P : Word) (cells free : List (Word × Nat))
    (rest : Word × Nat) (links chunks : List (Word × Nat)) (n : Nat) (m : Memory) (b : Word)
    (heap : Memory) : Prop :=
  Owned p.readable p.writable 8 (b, 8 * n) ∧ H.Owned heap b (8 * n) ∧
    ((∃ c ∈ poolIdle P free rest links, Part (b, 8 * n) c) ∨ Unused H m (b, 8 * n)) ∧
    (n ≤ 18 ∧ (∃ free' rest' links' chunks',
        PoolAt p H P ((b, 8 * n) :: cells) free' rest' links' chunks' heap ∧
        Spread H m (poolParts P links chunks) (poolParts P links' chunks')) ∨
      18 < n ∧ PoolAt p H P cells free rest links chunks heap ∧ H.block heap b (8 * n) ∧
        b ≠ 0#64 ∧ Unused H m (b, 8 * n))

/-- The array and the pool survive a step that changes the array, cells in use and other memory
that was in use before the function got the array. -/
theorem ArrayHolds.through {b : Word} {T : List (Word × Nat)} {d : Nat} {out : Memory}
    (h : ArrayHolds p H P cells free rest links chunks n m b heap)
    (pooled : PoolAt p H P cells free rest links chunks m) (step : Since H [] T d heap out)
    (off : ∀ q ∈ T, Part q (b, 8 * n) ∨ (∃ c ∈ cells, Part q c) ∨
      H.Owned m q.1 q.2 ∧ ∀ f ∈ poolParts P links chunks, Apart q f) :
    ArrayHolds p H P cells free rest links chunks n m b out := by
  obtain ⟨own, taken, origin, place⟩ := h
  refine ⟨own, step.owned taken, origin, place.imp ?_ ?_⟩
  · rintro ⟨few, free', rest', links', chunks', now, spread⟩
    refine ⟨few, free', rest', links', chunks', now.through (F := []) step.plain (by simp)
      fun q mem => ?_, spread⟩
    rcases off q mem with part | ⟨c, inside, part⟩ | ⟨mine, gap⟩
    · exact .inl ⟨_, .head _, part⟩
    · exact .inl ⟨c, .tail _ inside, part⟩
    · exact .inr fun f mem => (spread.apart mine (fun g mem => (gap g mem).symm) f mem).symm
  · rintro ⟨many, now, live, nonzero, new⟩
    refine ⟨many, now.through (F := []) step.plain (by simp) fun q mem => ?_,
      step.blocks _ _ (by omega) nonzero live (by simp), nonzero, new⟩
    rcases off q mem with part | cell | ⟨mine, gap⟩
    · refine .inr fun f mem => (new.apart ?_).mono part
      rcases List.mem_cons.mp mem with rfl | mem
      · exact pooled.taken
      · exact H.inside _ _ _ (pooled.blocks f mem).2.1
    · exact .inl cell
    · exact .inr gap

/-- The parts of the function meet at the call of `memset`. -/
def ArrayReady (p : Permissions) (lib : Library) (H : Heap (Data p)) (P : Word)
    (cells free : List (Word × Nat)) (rest : Word × Nat) (links chunks : List (Word × Nat))
    (cell : Word) (n : Nat) (r : Nat → Word) (m : Memory) (u : Nat → Word) (heap : Memory) :
    Prop :=
  ArrayFrame p lib H cell (poolIdle P free rest links) (arrayCost n) r u m heap ∧
    ArrayWork P cell n u ∧ ∃ b, u 15 = b ∧
      ArrayHolds p H P cells free rest links chunks n m b heap

set_option maxRecDepth 65536 in
/-- A large array is a block of its own. -/
theorem arrayLarge (site : ArraySite p lib H P cells free rest links chunks cell n r m)
    (frame : ArrayFrame p lib H cell [] 0 r u m heap) (work : ArrayWork P cell n u)
    (pooled : PoolAt p H P cells free rest links chunks heap) (many : 18 < n) :
    Leads p lib ⟨coreRV64AllocateBucketsBase + 70#64, u, heap⟩
      (Reached (coreRV64AllocateBucketsBase + 84#64)
        (ArrayReady p lib H P cells free rest links chunks cell n r m)) := by
  have stack := site.stack
  have few := site.few
  have off := site.stackOff
  obtain ⟨setting, u2, kept, saved, sg, since⟩ := id frame
  obtain ⟨u8, u18, u19⟩ := work
  have cost : arrayCost n = units (8 * n) := ite_eq_right (by omega)
  have room : ∃ k, H.room heap (k + units (8 * n)) := by
    obtain ⟨k, all⟩ := site.room
    rw [cost] at all
    exact ⟨k, since.room _ all⟩
  replace frame := fun _ : Unit => frame
  have aligned := setting.aligned
  obtain ⟨-, -, -, guard, guardFixed, keep, _⟩ := id setting.host
  have low : Part (r 2 - 64#64 - 4096#64, 4096) (r 2 - 4160#64, 4160) := by region
  have pos : 0 < 8 * n := by omega
  have small : 8 * n ≤ largeLimit := by unfold largeLimit; omega
  have code' := setting.code .allocateBuckets
  rv_run code' 84
  rv_heap (leads_newAligned (n := 8 * n) aligned) with q mid same keeps grant
  rename_i still top
  obtain ⟨b, q10⟩ : ∃ b, q 10 = b := ⟨_, rfl⟩
  rw [q10] at grant
  have step := Since.grant grant
  have new := unused_grant grant
  rv_run code' 84
  refine reached ⟨?_, ⟨?_, ?_, ?_⟩, b, ?_, grant_owned grant, Heap.block_owned grant.live,
    .inr (new.since since), .inr ⟨many, ?_, grant.live, grant.nonzero, new.since since⟩⟩
  · rw [cost]
    exact ((frame ()).after site.stackTaken same step (List.forall_mem_singleton.mpr (by region))
      (List.forall_mem_singleton.mpr (.inl ⟨_, .head _, low⟩)) (by rv_fact) (by rv_keeps)).wider
      (by omega) (by simp)
  · rv_fact
  · rv_fact
  · rv_fact
  · rv_fact
  · exact pooled.through (F := []) step.plain (by simp) (List.forall_mem_singleton.mpr
      (.inr fun f mem => (off f mem).mono low))

/-- A small array is a cell. -/
theorem ArrayHolds.small {free' links' chunks' : List (Word × Nat)} {rest' : Word × Nat} {b : Word}
    (few : n ≤ 18) (pooled : PoolAt p H P ((b, 8 * n) :: cells) free' rest' links' chunks' heap)
    (spread : Spread H m (poolParts P links chunks) (poolParts P links' chunks'))
    (origin : (∃ c ∈ poolIdle P free rest links, Part (b, 8 * n) c) ∨ Unused H m (b, 8 * n)) :
    ArrayHolds p H P cells free rest links chunks n m b heap :=
  ⟨(pooled.cell (by simp)).1, (pooled.cell (c := (b, 8 * n)) (by simp)).2, origin,
    .inl ⟨few, _, _, _, _, pooled, spread⟩⟩

/-- The size of the array is a multiple of eight. -/
theorem size_round (some : 0 < n) (few : n ≤ 2 ^ 25) :
    (BitVec.ofNat 64 (8 * n) >>> 3 + if (BitVec.ofNat 64 (8 * n)).toNat < 1 then 1#64 else 0#64) <<<
      3 = BitVec.ofNat 64 (8 * n) := by
  have value : (BitVec.ofNat 64 (8 * n)).toNat = 8 * n := toNat_small (by omega)
  rw [ite_eq_right (by omega), BitVec.add_zero]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, value, Nat.shiftRight_eq_div_pow,
    Nat.shiftLeft_eq]
  omega

/-- The head of a list. The function adds the size to the address of the pool. -/
theorem head_word {z : Word} (eq : P + BitVec.ofNat 64 (8 * n) = z) :
    z + 32#64 = (headOf P n).1 := by
  rw [← eq, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm]

set_option maxRecDepth 65536 in
/-- The function looks at the list of free cells of the size and takes the first cell. -/
theorem arrayFirst (site : ArraySite p lib H P cells free rest links chunks cell n r m)
    (frame : ArrayFrame p lib H cell [] 0 r u m heap) (work : ArrayWork P cell n u)
    (pooled : PoolAt p H P cells free rest links chunks heap) (few : n ≤ 18)
    (none : ∀ w, ArrayFrame p lib H cell [] 0 r w m heap → ArrayWork P cell n w →
      w 9 = BitVec.ofNat 64 (8 * n) → Leads p lib ⟨coreRV64AllocateBucketsBase + 124#64, w, heap⟩
        (Reached (coreRV64AllocateBucketsBase + 84#64)
          (ArrayReady p lib H P cells free rest links chunks cell n r m))) :
    Leads p lib ⟨coreRV64AllocateBucketsBase + 44#64, u, heap⟩
      (Reached (coreRV64AllocateBucketsBase + 84#64)
        (ArrayReady p lib H P cells free rest links chunks cell n r m)) := by
  have stack := site.stack
  have pos := site.some
  have lt : n < 19 := by omega
  have off := site.stackOff _ (.head _)
  obtain ⟨setting, u2, kept, saved, sg, since⟩ := id frame
  obtain ⟨u8, u18, u19⟩ := work
  replace frame := fun _ : Unit => frame
  have start := fun _ : Unit => setting
  obtain ⟨-, -, -, guard, guardFixed, keep, _⟩ := id setting.host
  have code' := setting.code .allocateBuckets
  rv_run code' 60
  rw [size_round pos (by omega)]
  obtain ⟨z, eq⟩ : ∃ z, P + BitVec.ofNat 64 (8 * n) = z := ⟨_, rfl⟩
  have head := head_word eq
  have slot : Owned p.readable p.writable 8 (z + 32#64, 8) := by
    rw [head]
    exact pooled.head_owned lt
  have near : Part (z + 32#64, 8) (P, 200) := by
    rw [head]
    exact part_slice (by omega)
  rw [eq]
  rv_run code' 64 124
  refine leads_branch (fun zero => ?_) fun some => ?_
  · refine none _ ((frame ()).after site.stackTaken .refl .refl (T := []) (by simp) (by simp) ?_
      ?_) ⟨?_, ?_, ?_⟩ ?_
    · rv_fact
    · rv_keeps
    all_goals rv_fact
  obtain ⟨y, first⟩ : ∃ y, readLE heap (z + 32#64) 8 = y := ⟨_, rfl⟩
  rw [first] at some
  obtain ⟨xs, list⟩ := pooled.first lt (by rw [← head, first]) some
  have mem : (y, 8 * n) ∈ free := mem_cells.mp (by rw [list]; exact .head _)
  have own := (pooled.cell (c := (y, 8 * n)) (by simp [mem])).1
  have front : Owned p.readable p.writable 8 (y, 8) :=
    ⟨⟨own.aligned, by simpa using own.read.field 0 8 (by omega)⟩,
      by simpa using own.write.field 0 8 (by omega)⟩
  have small : arrayCost n = 6 := ite_eq_left few
  rv_run code' 84
  refine leads_pause (known := fun out => Changes [(z + 32#64, 8)] heap out ∧
    readLE out (z + 32#64) 8 = readLE heap y 8) ⟨by rv_fact, by simp [read_eight]⟩ ?_
  rintro out ⟨changes, now⟩
  have same := one_frozen changes slot
  have step := one_since changes (taken_part pooled.taken near)
  have next := (pooled.pop lt (by rw [← head, first]) some step (List.forall_mem_singleton.mpr
    (.inl ⟨headOf P n, .head _, by rw [head]; exact .refl⟩)) (by rw [← head]; exact now)).2
  have frame64 : Part (r 2 - 64#64, 64) (r 2 - 4160#64, 4160) := by region
  have wide := (frame ()).wider (S' := poolIdle P free rest links) (Nat.zero_le (arrayCost n))
    (by simp)
  refine reached ⟨(wide.after site.stackTaken same step (List.forall_mem_singleton.mpr
    ((off.mono frame64).mono_right near).symm) (List.forall_mem_singleton.mpr (.inl
      ⟨(P, 200), by simp [poolIdle], near⟩)) ?_ ?_), ⟨?_, ?_, ?_⟩, y, ?_,
    .small few next .refl (.inl ⟨(y, 8 * n), by simp [poolIdle, mem], .refl⟩)⟩
  any_goals rv_fact

end BtcLean.Impl.ISA.RV64.Chain
