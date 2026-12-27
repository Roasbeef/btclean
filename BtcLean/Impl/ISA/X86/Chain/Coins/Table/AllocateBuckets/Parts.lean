import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.PoolTake
import BtcLean.Impl.ISA.RV64.WideFixed
import BtcLean.Impl.ISA.X86.Chain.Coins.Table.AllocateBuckets.Ready
import BtcLean.Impl.ISA.X86.Chain.Coins.Table.AllocateBuckets.Site
import BtcLean.Impl.ISA.X86.Chain.Reached

/-!
# The parts of the function that makes a bucket array on x86-64

Checked claims:

* `arrayStart`: the function has saved its registers and knows the size of the array.
* `arrayLarge`: an array of more than 144 bytes is a block of its own.
* `arrayFirst`: a small array is a free cell of its size, if there is one.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (PoolAt Since Sparing Unused arrayCost grant_owned headOf
  mem_cells one_frozen one_since part_slice poolIdle poolParts shift_three taken_part
  unused_grant ArrayHolds)
open BtcLean.Impl.ISA.RV64.Wide (Frozen)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {P fs : Word}
  {cells free : List (Word × Nat)} {rest : Word × Nat} {links chunks : List (Word × Nat)}
  {n : Nat} {r u : Nat → Word} {f g : Flags} {m heap : Memory}

set_option maxRecDepth 65536 in
/-- The entry of the function. -/
theorem arrayStart (site : ArraySite p lib H P cells free rest links chunks fs n r m) :
    Leads p lib ⟨coreAMD64AllocateBucketsBase, r, f, m, fs⟩
      (Reached (coreAMD64AllocateBucketsBase + 39#64) fs fun u heap =>
        ArrayFrame p lib H P fs n [] 0 r u m heap ∧
          PoolAt (user p) H P cells free rest links chunks heap) := by
  have few := site.few
  obtain ⟨setting, link, df, stack, top, taken, owner, pool, zero, count, -, -, pooled, stackOff,
    -⟩ := site
  have object : Shown (reads p) 8 (P, 200) := pooled.object.toShown
  have off := stackOff _ (.head _)
  have guard := setting.host.guard
  have guardFixed := setting.host.guardFixed
  have start := fun _ : Unit => setting
  have code' := setting.code .allocateBuckets
  x_run code' 39
  refine leads_pause (known := fun out => Changes [(r 4 - 4152#64, 4152)] m out ∧
    readLE out (r 4) 8 = readLE m (r 4) 8 ∧ readLE out (r 4 - 8#64) 8 = r 12 ∧
    readLE out (r 4 - 16#64) 8 = r 5 ∧ readLE out (r 4 - 24#64) 8 = r 3 ∧
    readLE out (r 4 - 32#64) 8 = readLE out (fs + 40#64) 8) ?_ ?_
  · refine ⟨by region, ?_, ?_, ?_, ?_, ?_⟩ <;> x_fact
  rintro out ⟨changes, back, s12, s5, s3, sg⟩
  have same := one_frozen (p := user p) changes stack
  have since := one_since (H := H) changes (taken_part taken (.head (by omega)))
  refine reached ⟨⟨(start ()).frozen same, ?_, ?_, ?_, ?_, ?_, back, s12, s5, s3, sg, since⟩,
    pooled.through (F := []) since.plain (by simp) (List.forall_mem_singleton.mpr
      (.inr fun f mem => (stackOff f mem).mono (.head (by omega))))⟩
  all_goals x_fact
  exact shift_three n

set_option maxRecDepth 65536 in
/-- A large array is a block of its own. -/
theorem arrayLarge (site : ArraySite p lib H P cells free rest links chunks fs n r m)
    (frame : ArrayFrame p lib H P fs n [] 0 r u m heap)
    (pooled : PoolAt (user p) H P cells free rest links chunks heap) (many : 18 < n) :
    Leads p lib ⟨coreAMD64AllocateBucketsBase + 192#64, u, g, heap, fs⟩
      (Reached (coreAMD64AllocateBucketsBase + 85#64) fs fun w out =>
        ∃ b, ArrayReady p lib H P fs cells free rest links chunks n b r w m out) := by
  have stack := site.stack
  have taken := site.stackTaken
  have few := site.few
  have off := site.stackOff
  obtain ⟨setting, u12, u3, u4, kept, df, back, s12, s5, s3, sg, since⟩ := id frame
  have cost : arrayCost n = units (8 * n) := ite_eq_right (by omega)
  have wide : ArrayFrame p lib H P fs n (poolIdle P free rest links) 0 r u m heap :=
    { frame with since := since.parts (by simp [Part.refl]) }
  replace wide := fun _ : Unit => wide
  replace frame := fun _ : Unit => frame
  have aligned := setting.aligned
  have keep := setting.host.keep
  have guardFixed := setting.host.guardFixed
  have pos : 0 < 8 * n := by omega
  have small : 8 * n ≤ largeLimit := by unfold largeLimit; omega
  have code' := setting.code .allocateBuckets
  x_run code' 85
  have push : Changes [(r 4 - 48#64, 8)] heap
      (storeLE 8 heap (r 4 + 18446744073709551568#64) 6956733#64) := by region
  have pushStep := one_since (H := H) push (since.owned (taken_part taken (by region)))
  have room : ∃ k, H.room (storeLE 8 heap (r 4 + 18446744073709551568#64) 6956733#64)
      (k + units (8 * n)) := by
    obtain ⟨k, all⟩ := site.room
    rw [cost] at all
    exact ⟨k, pushStep.room _ (since.room _ all)⟩
  x_heap (leads_newAligned (n := 8 * n) aligned (room := room)) with q mid same keeps grant
  rename_i kept1 forward top
  obtain ⟨b, q0⟩ : ∃ b, q 0 = b := ⟨_, rfl⟩
  rw [q0] at grant
  rw [show r 4 + 18446744073709547472#64 = r 4 - 4144#64 by bv_omega] at grant keeps
  replace top : q 4 = r 4 - 40#64 := by rw [top]; bv_omega
  clear df
  x_run code' 85
  have low : Part (r 4 - 4144#64, 4096) (r 4 - 4152#64, 4152) := by region
  have samePush := one_frozen (p := user p) push
    (show Owned (reads p) (writes p) 1 (r 4 - 48#64, 8) by region)
  have one := Since.grant grant
  have new := unused_grant grant
  have step := (pushStep.parts (T := [(r 4 - 48#64, 8), (r 4 - 4144#64, 4096)])
    (by simp [Part.refl])).trans (one.parts (T := [(r 4 - 48#64, 8), (r 4 - 4144#64, 4096)])
    (by simp [Part.refl])) (by simp) (by simp [Part.refl])
  have fresh := (new.since pushStep).since since
  have after := (wide ()).after taken (samePush.trans same) step (w := put q 1 b)
    (by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨by region, by region⟩)
    (by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨.inl ⟨_, .head _, by region⟩, .inl ⟨_, .head _, low⟩⟩)
    (by x_keeps) (by x_fact)
  have whole : PoolAt (user p) H P cells free rest links chunks mid :=
    pooled.through (F := []) step.plain (by simp) (by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨.inr fun f mem => (off f mem).mono (by region),
        .inr fun f mem => (off f mem).mono (by region)⟩)
  refine reached ⟨b, { after with
    since := by
      rw [cost]
      exact after.since.less (by omega)
    u1 := by x_fact
    holds := ⟨grant_owned (p := user p) grant, Heap.block_owned grant.live, .inr fresh,
      .inr ⟨many, whole, grant.live, grant.nonzero, fresh⟩⟩ }⟩

set_option maxRecDepth 65536 in
/-- The function looks at the list of free cells of the size and takes the first cell. -/
theorem arrayFirst (site : ArraySite p lib H P cells free rest links chunks fs n r m)
    (frame : ArrayFrame p lib H P fs n [] 0 r u m heap)
    (pooled : PoolAt (user p) H P cells free rest links chunks heap) (few : n ≤ 18)
    {post : State → Prop}
    (none : ∀ w g, ArrayFrame p lib H P fs n [] 0 r w m heap → w 0 = BitVec.ofNat 64 n →
      Leads p lib ⟨coreAMD64AllocateBucketsBase + 136#64, w, g, heap, fs⟩ post)
    (some_ : ∀ w g out b, ArrayReady p lib H P fs cells free rest links chunks n b r w m out →
      Leads p lib ⟨coreAMD64AllocateBucketsBase + 85#64, w, g, out, fs⟩ post) :
    Leads p lib ⟨coreAMD64AllocateBucketsBase + 52#64, u, g, heap, fs⟩ post := by
  have stack := site.stack
  have pos := site.some
  have lt : n < 19 := by omega
  have off := site.stackOff _ (.head _)
  obtain ⟨setting, u12, u3, u4, kept, df, back, s12, s5, s3, sg, since⟩ := id frame
  have object : Owned (reads p) (writes p) 8 (P, 200) := pooled.object
  have slot : Owned (reads p) (writes p) 8 (headOf P n) := pooled.head_owned lt
  have start := fun _ : Unit => setting
  have code' := setting.code .allocateBuckets
  have index : BitVec.ofNat 64 (8 * n) >>> 3 +
      (if (BitVec.ofNat 64 (8 * n)).toNat < 1 then 1#64 else 0#64) = BitVec.ofNat 64 n := by
    clear * - lt pos
    interval_cases n <;> decide
  x_run code' 67
  rw [index]
  x_run code' 77 136
  have head : P + (BitVec.ofNat 64 n <<< 3 + 32#64) = (headOf P n).1 := by
    rw [shift_three, ← BitVec.ofNat_add, Nat.add_comm]
  rw [head]
  refine leads_branch (fun zero => ?_) fun filled => ?_
  · refine none _ _ ((frame).after site.stackTaken .refl .refl (T := []) (by simp) (by simp) ?_
      ?_) ?_
    · x_keeps
    · x_fact
    · x_fact
  obtain ⟨y, first⟩ : ∃ y, readLE heap (headOf P n).1 8 = y := ⟨_, rfl⟩
  rw [first] at filled ⊢
  obtain ⟨xs, list⟩ := pooled.first lt first filled
  have mem : (y, 8 * n) ∈ free := mem_cells.mp (by rw [list]; exact .head _)
  have own := (pooled.cell (c := (y, 8 * n)) (by simp [mem])).1
  have front : Owned (reads p) (writes p) 8 (y, 8) :=
    ⟨⟨own.aligned, by simpa using own.read.field 0 8 (by omega)⟩,
      by simpa using own.write.field 0 8 (by omega)⟩
  x_run code' 85
  have near : Part (headOf P n) (P, 200) := part_slice (by omega)
  rw [head]
  refine leads_pause (known := fun out => Changes [headOf P n] heap out ∧
    readLE out (headOf P n).1 8 = readLE heap y 8) ?_ ?_
  · exact ⟨by simp only [headOf]; region, by rw [read_eight]⟩
  rintro out ⟨changes, now⟩
  have same := one_frozen (p := user p) changes slot
  have step := one_since (H := H) changes (taken_part pooled.taken near)
  have next := (pooled.pop lt first filled step (by simp [Sparing, Part.refl]) now).2
  have wide : ArrayFrame p lib H P fs n (poolIdle P free rest links) 0 r u m heap :=
    { frame with since := since.parts (by simp [Part.refl]) }
  have after := wide.after site.stackTaken same step
    (w := put (put (put u 2 (readLE heap y 8)) 1 y) 0 (BitVec.ofNat 64 n))
    (List.forall_mem_singleton.mpr ((off.mono (by region)).mono_right near).symm)
    (List.forall_mem_singleton.mpr (.inl ⟨(P, 200), by simp [poolIdle], near⟩))
    (by x_keeps) (by x_fact)
  have cost : arrayCost n = 6 := ite_eq_left few
  refine some_ _ _ _ y { after with
    since := by
      rw [cost]
      exact after.since.less (by omega)
    u1 := by x_fact
    holds := .small few next .refl (.inl ⟨(y, 8 * n), by simp [poolIdle, mem], .refl⟩) }

end BtcLean.Impl.ISA.X86.Chain
