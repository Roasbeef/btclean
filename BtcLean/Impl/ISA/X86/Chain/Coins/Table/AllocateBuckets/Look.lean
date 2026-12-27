import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.PoolRefill
import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.PoolTake
import BtcLean.Impl.ISA.RV64.Chain.TimeArray
import BtcLean.Impl.ISA.RV64.WideFixed
import BtcLean.Impl.ISA.X86.Chain.Coins.Table.AllocateBuckets.End
import BtcLean.Impl.ISA.X86.Chain.Coins.Table.AllocateBuckets.Ready
import BtcLean.Impl.ISA.X86.Chain.Coins.Table.AllocateBuckets.Site
import BtcLean.Impl.ISA.X86.Chain.Reached

/-!
# A bucket array from the end of a chunk on x86-64

Checked claims:

* `arrayCut`: a small array is the start of the unused end of the last chunk.
* `arrayLook`: the function can cut the array off the unused end, or the end is a free cell and
  the function goes on to the request for a new chunk.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (ArrayHolds PoolAt PoolHeld Since Sparing arrayCost headOf
  one_frozen one_since part_slice poolIdle poolParts shift_three taken_part)
open BtcLean.Impl.ISA.RV64.Wide (Frozen)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {P fs : Word}
  {cells free : List (Word × Nat)} {rest rest' : Word × Nat} {links chunks : List (Word × Nat)}
  {n : Nat} {r u : Nat → Word} {g : Flags} {m heap : Memory}

set_option maxRecDepth 65536 in
/-- The function cuts the array off the unused end. -/
theorem arrayCut (site : ArraySite p lib H P cells free rest links chunks fs n r m)
    (few : n ≤ 18)
    (ready : ArrayEnd p lib H P fs cells free rest links chunks n rest' r u m heap) :
    Leads p lib ⟨coreAMD64AllocateBucketsBase + 168#64, u, g, heap, fs⟩
      (Reached (coreAMD64AllocateBucketsBase + 85#64) fs fun w out =>
        ∃ b, ArrayReady p lib H P fs cells free rest links chunks n b r w m out) := by
  have stack := site.stack
  have off := site.stackOff _ (.head _)
  obtain ⟨⟨setting, u12, u3, u4, kept, df, back, s12, s5, s3, sg, since⟩, u1, u5, large,
    ⟨free', links', chunks', pooled, spread⟩, origin⟩ := ready
  obtain ⟨y, k⟩ := rest'
  dsimp only at u1 large
  have object : Owned (reads p) (writes p) 8 (P, 200) := pooled.object
  have guardFixed := setting.host.guardFixed
  have start := fun _ : Unit => setting
  have code' := setting.code .allocateBuckets
  x_run code' 85
  refine leads_pause (known := fun out => Changes [(P + 184#64, 8)] heap out ∧
    readLE out (P + 184#64) 8 = y + BitVec.ofNat 64 (8 * n)) ⟨by region, by x_fact⟩ ?_
  rintro out ⟨changes, now⟩
  have slot : Owned (reads p) (writes p) 8 (P + 184#64, 8) := by region
  have same := one_frozen (p := user p) changes slot
  have step := one_since (H := H) changes
    (taken_part pooled.taken (part_slice (o := 184) (k := 8) (by omega)))
  have next := pooled.cut large (by omega) step (by simp [Sparing, Part.refl]) now
  have total := since.trans step (by simp) (List.forall_mem_singleton.mpr
    (.inl ⟨(P, 200), by simp [poolIdle], part_slice (by omega)⟩))
  have first : Part (y, 8 * n) (y, k) := .head large
  have back' : readLE out (r 4) 8 = readLE m (r 4) 8 :=
    (changes.read (a := r 4) (n := 8) (by region)).trans back
  have s12' : readLE out (r 4 - 8#64) 8 = r 12 :=
    (changes.read (a := r 4 - 8#64) (n := 8) (by region)).trans s12
  have s5' : readLE out (r 4 - 16#64) 8 = r 5 :=
    (changes.read (a := r 4 - 16#64) (n := 8) (by region)).trans s5
  have s3' : readLE out (r 4 - 24#64) 8 = r 3 :=
    (changes.read (a := r 4 - 24#64) (n := 8) (by region)).trans s3
  have sg' : readLE out (r 4 - 32#64) 8 = readLE out (fs + 40#64) 8 :=
    ((changes.read (a := r 4 - 32#64) (n := 8) (by region)).trans sg).trans
      (Frozen.read same guardFixed).symm
  have start' := fun _ : Unit => (start ()).frozen same
  have cost : arrayCost n = 6 := ite_eq_left few
  refine reached ⟨y, { (⟨start' (), ?_, ?_, ?_, ?_, ?_, back', s12', s5', s3', sg', total⟩ :
      ArrayFrame p lib H P fs n (poolIdle P free rest links) 6 r
        (put u 0 (y + BitVec.ofNat 64 (8 * n))) m out) with
    since := cost ▸ total
    u1 := ?_
    holds := .small few next spread
      (origin.imp (fun ⟨c, mem, part⟩ => ⟨c, mem, first.trans part⟩)
        fun new x hit => new x (first x hit)) }⟩
  all_goals x_fact

set_option maxRecDepth 65536 in
/-- No cell of the size is free. The function looks at the unused end. -/
theorem arrayLook (site : ArraySite p lib H P cells free rest links chunks fs n r m)
    (few : n ≤ 18) (frame : ArrayFrame p lib H P fs n [] 0 r u m heap)
    (u0 : u 0 = BitVec.ofNat 64 n)
    (pooled : PoolAt (user p) H P cells free rest links chunks heap) {post : State → Prop}
    (ready : ∀ w g out,
      ArrayEnd p lib H P fs cells free rest links chunks n rest r w m out →
      Leads p lib ⟨coreAMD64AllocateBucketsBase + 168#64, w, g, out, fs⟩ post)
    (short : ∀ w g out, ArrayFrame p lib H P fs n (poolIdle P free rest links) 0 r w m out →
      w 5 = BitVec.ofNat 64 (8 * n) →
      (∃ free' rest', PoolHeld (user p) H P cells free' rest' links chunks out) →
      Leads p lib ⟨coreAMD64AllocateBucketsBase + 238#64, w, g, out, fs⟩ post) :
    Leads p lib ⟨coreAMD64AllocateBucketsBase + 136#64, u, g, heap, fs⟩ post := by
  have taken := site.stackTaken
  have stack := site.stack
  have pos := site.some
  have off := site.stackOff _ (.head _)
  obtain ⟨setting, u12, u3, u4, kept, df, back, s12, s5, s3, sg, since⟩ := id frame
  have object : Owned (reads p) (writes p) 8 (P, 200) := pooled.object
  have own := pooled.cell (.head _)
  have gap := pooled.beside (.head _) _ (.head _)
  have first := pooled.start
  have last := pooled.stop
  have whole := pooled.whole
  have small := pooled.short
  obtain ⟨y, k⟩ := rest
  dsimp only at first last whole small own gap
  have wide : ArrayFrame p lib H P fs n (poolIdle P free (y, k) links) 0 r u m heap :=
    { frame with since := since.parts (by simp [Part.refl]) }
  replace wide := fun _ : Unit => wide
  replace frame := fun _ : Unit => frame
  have start := fun _ : Unit => setting
  have code' := setting.code .allocateBuckets
  x_run code' 168 216
  have sum : y + BitVec.ofNat 64 k - y = BitVec.ofNat 64 k := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel]
  have value (j : Nat) (le : j ≤ 262144) : (BitVec.ofNat 64 j).toInt = j := by
    have eq : (BitVec.ofNat 64 j).toNat = j := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.toInt_eq_toNat_of_lt (by omega), eq]
  rw [sum, shift_three, value k small, value (8 * n) (by omega)]
  refine leads_branch (fun less => ?_) fun many => ?_
  · replace less : k < 8 * n := by omega
    x_run code' 168 238
    refine leads_branch (fun zero => ?_) fun some => ?_
    · refine short _ _ _ ((wide ()).after taken .refl .refl (T := []) (by simp) (by simp) ?_ ?_)
        ?_ ⟨_, _, pooled.toPoolHeld⟩
      · x_keeps
      · x_fact
      · x_fact
    · obtain ⟨i, rfl⟩ : ∃ i, k = 8 * i := ⟨k / 8, by omega⟩
      have pos' : 0 < i := Nat.pos_of_ne_zero fun zero => some (by rw [zero])
      have lt : i < 19 := by omega
      have shift : BitVec.ofNat 64 (8 * i) >>> 3 = BitVec.ofNat 64 i := by
        clear * - lt
        revert i
        decide
      have slot : Owned (reads p) (writes p) 8 (headOf P i) := pooled.head_owned lt
      have front : Owned (reads p) (writes p) 8 (y, 8) :=
        ⟨⟨own.1.aligned, by simpa using own.1.read.field 0 8 (by omega)⟩,
          by simpa using own.1.write.field 0 8 (by omega)⟩
      x_run code' 238
      have head : P + (BitVec.ofNat 64 (8 * i) >>> 3 <<< 3 + 32#64) = (headOf P i).1 := by
        rw [shift, shift_three, ← BitVec.ofNat_add, Nat.add_comm]
      have near : Part (headOf P i) (P, 200) := part_slice (by omega)
      have away : Apart (headOf P i) (y, 8) := (gap.mono near).mono_right (.head (by omega))
      rw [head]
      refine leads_pause (known := fun out => Changes [headOf P i, (y, 8)] heap out ∧
        readLE out y 8 = readLE heap (headOf P i).1 8 ∧ readLE out (headOf P i).1 8 = y) ?_ ?_
      · refine ⟨?_, by x_fact, ?_⟩
        · simp only [headOf]
          region
        · x_fact
          simp only [BitVec.setWidth_eq, BitVec.ushiftRight_zero]
      rintro out ⟨changes, link, now⟩
      obtain ⟨idle, step, same⟩ := pooled.spared pos' lt changes link now
      have low : Part (y, 8) (y, 8 * i) := .head (by omega)
      have inside : ∀ q ∈ [headOf P i, (y, 8)],
          ∃ c ∈ poolIdle P free (y, 8 * i) links, Part q c := by
        simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
        exact ⟨⟨_, .head _, near⟩, ⟨_, by simp [poolIdle], low⟩⟩
      refine short _ _ _ ((wide ()).after taken same step ?_ (fun q mem => .inl ?_) ?_ ?_)
        ?_ ⟨_, _, idle⟩
      · have clear := pooled.off (.head _) site.stackOff
        have frame48 : Part (r 4 - 40#64, 48) (r 4 - 4152#64, 4160) := by region
        simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
        exact ⟨((off.mono frame48).mono_right near).symm,
          ((clear.mono frame48).mono_right low).symm⟩
      · obtain ⟨c, mem, part⟩ := inside q mem
        exact ⟨c, .tail _ mem, part⟩
      · x_keeps
      · x_fact
      · x_fact
  · replace many : 8 * n ≤ k := by omega
    have after := (wide ()).after taken .refl .refl (T := []) (by simp) (by simp)
      (w := put (put (put u 5 (BitVec.ofNat 64 (8 * n))) 1 y) 0 (BitVec.ofNat 64 k))
      (by x_keeps) (by x_fact)
    refine ready _ _ _ { after with
      since := after.since.less (by omega)
      u1 := by x_fact
      u5 := by x_fact
      large := many
      pooled := ⟨_, _, _, pooled, .refl⟩
      origin := .inl ⟨_, by simp [poolIdle], .refl⟩ }

end BtcLean.Impl.ISA.X86.Chain
