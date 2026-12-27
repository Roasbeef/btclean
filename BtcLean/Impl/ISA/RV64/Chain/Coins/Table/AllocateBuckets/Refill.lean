import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.AllocateBuckets.Parts
import BtcLean.Impl.ISA.RV64.Chain.Coins.Table.ListHook

/-!
# A bucket array from the last chunk or from a new one

Checked claims:

* `arrayCut`: a small array is the start of the unused end of the last chunk.
* `arrayLook`: the function looks at the size of the unused end.
* `arrayChunk`: the function asks for a new chunk.
* `arrayLink`: the function puts the chunk into the list of chunks.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {P b cell : Word}
  {cells free free' : List (Word × Nat)} {rest rest' : Word × Nat}
  {links chunks : List (Word × Nat)} {n : Nat} {r u : Nat → Word} {m heap : Memory}
  {post : State → Prop}

/-- The unused end `rest'` of the last chunk has room for the array. -/
def ArrayEnd (p : Permissions) (lib : Library) (H : Heap (Data p)) (P : Word)
    (cells free : List (Word × Nat)) (rest : Word × Nat) (links chunks : List (Word × Nat))
    (cell : Word) (n : Nat) (r : Nat → Word) (m : Memory) (u : Nat → Word) (heap : Memory) :
    Prop :=
  ArrayFrame p lib H cell (poolIdle P free rest links) 6 r u m heap ∧ ArrayWork P cell n u ∧
    u 9 = BitVec.ofNat 64 (8 * n) ∧ ∃ rest' free' links' chunks', u 15 = rest'.1 ∧
      8 * n ≤ rest'.2 ∧ PoolAt p H P cells free' rest' links' chunks' heap ∧
      Spread H m (poolParts P links chunks) (poolParts P links' chunks') ∧
      ((∃ c ∈ poolIdle P free rest links, Part rest' c) ∨ Unused H m rest')

set_option maxRecDepth 65536 in
/-- The function cuts the array off the unused end. -/
theorem arrayCut (site : ArraySite p lib H P cells free rest links chunks cell n r m)
    (few : n ≤ 18) (ready : ArrayEnd p lib H P cells free rest links chunks cell n r m u heap) :
    Leads p lib ⟨coreRV64AllocateBucketsBase + 138#64, u, heap⟩
      (Reached (coreRV64AllocateBucketsBase + 84#64)
        (ArrayReady p lib H P cells free rest links chunks cell n r m)) := by
  have stack := site.stack
  have off := site.stackOff _ (.head _)
  obtain ⟨frame, ⟨u8, u18, u19⟩, u9, ⟨y, k⟩, free', links', chunks', u15, large, pooled, spread,
    origin⟩ := ready
  obtain ⟨setting, u2, kept, saved, sg, since⟩ := id frame
  replace frame := fun _ : Unit => frame
  dsimp only at u15 large
  have object := pooled.object
  have near : Part (P + 184#64, 8) (P, 200) := part_slice (o := 184) (by omega)
  have slot : Owned p.readable p.writable 8 (P + 184#64, 8) := by region
  have small : arrayCost n = 6 := ite_eq_left few
  obtain ⟨-, -, -, guard, guardFixed, keep, _⟩ := id setting.host
  have code' := setting.code .allocateBuckets
  rv_run code' 84
  refine leads_pause (known := fun out => Changes [(P + 184#64, 8)] heap out ∧
    readLE out (P + 184#64) 8 = y + BitVec.ofNat 64 (8 * n)) ⟨by rv_fact, ?_⟩ ?_
  · rw [read_eight, BitVec.add_comm]
  rintro out ⟨changes, now⟩
  have same := one_frozen changes slot
  have step := one_since changes (taken_part pooled.taken near)
  have next := pooled.cut large (by omega) step (by simp [Sparing, Part.refl]) now
  have frame64 : Part (r 2 - 64#64, 64) (r 2 - 4160#64, 4160) := by region
  have first : Part (y, 8 * n) (y, k) := .head large
  refine reached ⟨?_, ⟨?_, ?_, ?_⟩, y, ?_, .small few next spread
    (origin.imp (fun ⟨c, mem, part⟩ => ⟨c, mem, first.trans part⟩) fun new x hit =>
      new x (first x hit))⟩
  · rw [small]
    exact (frame ()).after site.stackTaken same step (List.forall_mem_singleton.mpr
      ((off.mono frame64).mono_right near).symm) (List.forall_mem_singleton.mpr (.inl
        ⟨(P, 200), by simp [poolIdle], near⟩)) (by rv_fact) (by rv_keeps)
  all_goals rv_fact

set_option maxRecDepth 65536 in
/-- No cell of the size is free. The function looks at the unused end. -/
theorem arrayLook (site : ArraySite p lib H P cells free rest links chunks cell n r m)
    (few : n ≤ 18) (frame : ArrayFrame p lib H cell [] 0 r u m heap) (work : ArrayWork P cell n u)
    (u9 : u 9 = BitVec.ofNat 64 (8 * n)) (pooled : PoolAt p H P cells free rest links chunks heap)
    (ready : ∀ w out, ArrayEnd p lib H P cells free rest links chunks cell n r m w out →
      Leads p lib ⟨coreRV64AllocateBucketsBase + 138#64, w, out⟩ post)
    (short : ∀ w out, ArrayFrame p lib H cell (poolIdle P free rest links) 0 r w m out →
      ArrayWork P cell n w → w 9 = BitVec.ofNat 64 (8 * n) →
      (∃ free' rest', PoolHeld p H P cells free' rest' links chunks out) →
      Leads p lib ⟨coreRV64AllocateBucketsBase + 158#64, w, out⟩ post) :
    Leads p lib ⟨coreRV64AllocateBucketsBase + 124#64, u, heap⟩ post := by
  have taken := site.stackTaken
  have stack := site.stack
  have off := site.stackOff _ (.head _)
  obtain ⟨u8, u18, u19⟩ := work
  obtain ⟨setting, u2, kept, saved, sg, since⟩ := id frame
  have object := pooled.object
  have own := pooled.cell (.head _)
  have gap := pooled.beside (.head _) _ (.head _)
  have first := pooled.start
  have last := pooled.stop
  have whole := pooled.whole
  have small := pooled.short
  obtain ⟨y, k⟩ := rest
  dsimp only at first last whole small own gap
  have wide := frame.wider (S' := poolIdle P free (y, k) links) (Nat.zero_le 0) (by simp)
  replace wide := fun _ : Unit => wide
  replace frame := fun _ : Unit => frame
  have code' := setting.code .allocateBuckets
  rv_run code' 138 158
  have sum : y + BitVec.ofNat 64 k - y = BitVec.ofNat 64 k := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel]
  have value (j : Nat) (le : j ≤ 262144) : (BitVec.ofNat 64 j).toInt = j := by
    have eq : (BitVec.ofNat 64 j).toNat = j := toNat_small (by omega)
    rw [BitVec.toInt_eq_toNat_of_lt (by omega), eq]
  rw [sum, value k small, value (8 * n) (by omega)]
  refine leads_branch (fun less => ?_) fun many => ?_
  · replace less : k < 8 * n := by omega
    rv_run code' 138 158
    refine leads_branch (fun zero => ?_) fun some => ?_
    · refine short _ _ ((wide ()).after taken .refl .refl (T := []) (by simp) (by simp) ?_ ?_)
        ⟨?_, ?_, ?_⟩ ?_ ⟨_, _, pooled.toPoolHeld⟩
      · rv_fact
      · rv_keeps
      all_goals rv_fact
    · obtain ⟨i, rfl⟩ : ∃ i, k = 8 * i := ⟨k / 8, by omega⟩
      have pos : 0 < i := Nat.pos_of_ne_zero fun zero => some (by rw [zero])
      have lt : i < 19 := by omega
      have mask : BitVec.ofNat 64 (8 * i) &&& 18446744073709551608#64 = BitVec.ofNat 64
          (8 * i) := by
        clear * - lt
        revert i
        decide
      obtain ⟨z, eq⟩ : ∃ z, P + BitVec.ofNat 64 (8 * i) = z := ⟨_, rfl⟩
      have head := head_word eq
      rw [BitVec.add_comm] at eq
      have slot : Owned p.readable p.writable 8 (z + 32#64, 8) := by
        rw [head]
        exact pooled.head_owned lt
      have front : Owned p.readable p.writable 8 (y, 8) :=
        ⟨⟨own.1.aligned, by simpa using own.1.read.field 0 8 (by omega)⟩,
          by simpa using own.1.write.field 0 8 (by omega)⟩
      have near : Part (z + 32#64, 8) (P, 200) := by
        rw [head]
        exact part_slice (by omega)
      have away : Apart (z + 32#64, 8) (y, 8) := (gap.mono near).mono_right (.head (by omega))
      rv_run code' 152
      rw [mask, eq]
      rv_run code' 158
      refine leads_pause (known := fun out => Changes [(z + 32#64, 8), (y, 8)] heap out ∧
        readLE out y 8 = readLE heap (z + 32#64) 8 ∧ readLE out (z + 32#64) 8 = y) ?_ ?_
      · refine ⟨?_, ?_, ?_⟩ <;> rv_fact
      rintro out ⟨changes, link, now⟩
      rw [head] at changes link now near
      obtain ⟨idle, step, same⟩ := pooled.spared pos lt changes link now
      have low : Part (y, 8) (y, 8 * i) := .head (by omega)
      have inside : ∀ q ∈ [headOf P i, (y, 8)], ∃ c ∈ poolIdle P free (y, 8 * i) links,
          Part q c := by
        simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
        exact ⟨⟨_, .head _, near⟩, ⟨_, by simp [poolIdle], low⟩⟩
      refine short _ _ ((wide ()).after taken same step ?_ (fun q mem => .inl ?_) ?_ ?_)
        ⟨?_, ?_, ?_⟩ ?_ ⟨_, _, idle⟩
      · have frame64 : Part (r 2 - 64#64, 64) (r 2 - 4160#64, 4160) := by region
        have clear := pooled.off (.head _) site.stackOff
        simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
        exact ⟨((off.mono frame64).mono_right near).symm, ((clear.mono frame64).mono_right
          low).symm⟩
      · obtain ⟨c, mem, part⟩ := inside q mem
        exact ⟨c, .tail _ mem, part⟩
      · rv_fact
      · rv_keeps
      all_goals rv_fact
  · replace many : 8 * n ≤ k := by omega
    refine ready _ _ ⟨(wide ()).wider (by omega) (fun q mem => ⟨q, mem, .refl⟩) |>.after taken .refl
      .refl (T := []) (by simp) (by simp) ?_ ?_, ⟨?_, ?_, ?_⟩, ?_,
        (y, k), _, _, _, ?_, many, pooled,
      .refl, .inl ⟨_, by simp [poolIdle], .refl⟩⟩
    · rv_fact
    · rv_keeps
    all_goals rv_fact

set_option maxRecDepth 65536 in
/-- The pool has a new chunk `b`, which is not in its list yet. -/
theorem arrayChunk (site : ArraySite p lib H P cells free rest links chunks cell n r m)
    (few : n ≤ 18) (frame : ArrayFrame p lib H cell (poolIdle P free rest links) 0 r u m heap)
    (work : ArrayWork P cell n u) (u9 : u 9 = BitVec.ofNat 64 (8 * n))
    (pooled : PoolHeld p H P cells free' rest' links chunks heap) :
    Leads p lib ⟨coreRV64AllocateBucketsBase + 158#64, u, heap⟩
      (Reached (coreRV64AllocateBucketsBase + 186#64) fun w out =>
        ArrayFrame p lib H cell (poolIdle P free rest links) 5 r w m out ∧ ArrayWork P cell n w ∧
          w 9 = BitVec.ofNat 64 (8 * n) ∧ ∃ b,
          PoolHeld p H P cells free' (b, 262144) links ((b, 262144) :: chunks) out ∧
          readLE out (P + 184#64) 8 = b ∧ readLE out (P + 192#64) 8 = b + 262144#64 ∧
          Unused H m (b, 262144)) := by
  have taken := site.stackTaken
  have stack := site.stack
  have off := site.stackOff _ (.head _)
  obtain ⟨u8, u18, u19⟩ := work
  obtain ⟨setting, u2, kept, saved, sg, since⟩ := id frame
  have object := pooled.object
  have size := pooled.size
  have cost : arrayCost n = 6 := ite_eq_left few
  have room : ∃ k, H.room heap (k + units 262144) := by
    obtain ⟨k, all⟩ := site.room
    rw [cost] at all
    exact ⟨k + 1, since.room _ all⟩
  replace frame := fun _ : Unit => frame
  have aligned := setting.aligned
  obtain ⟨-, -, -, guard, guardFixed, keep, _⟩ := id setting.host
  have code' := setting.code .allocateBuckets
  rv_run code' 186
  rv_heap (leads_newAligned (n := 262144) aligned) with q mid same keeps grant
  rename_i still top
  obtain ⟨b, q10⟩ : ∃ b, q 10 = b := ⟨_, rfl⟩
  rw [q10] at grant
  have low : Part (r 2 - 64#64 - 4096#64, 4096) (r 2 - 4160#64, 4160) := by region
  have size : readLE mid P 8 = 262144#64 := (read_copied (copy_head
    (keeps_copy keeps pooled.taken (by simpa using off.mono low)) (by omega))).trans size
  rv_run code' 186
  refine leads_pause (known := fun out => Changes [(P + 184#64, 16)] mid out ∧
    readLE out (P + 184#64) 8 = b ∧ readLE out (P + 192#64) 8 = b + 262144#64) ?_ ?_
  · refine ⟨?_, ?_, ?_⟩ <;> rv_fact
  rintro out ⟨changes, first, last⟩
  have bounds : Part (P + 184#64, 16) (P, 200) := part_slice (o := 184) (by omega)
  obtain ⟨held, step, same2, new⟩ := pooled.chunked
    (fun f mem => (site.stackOff f mem).mono low) grant changes
  have frame64 : Part (r 2 - 64#64, 64) (r 2 - 4160#64, 4160) := by region
  refine reached ⟨(frame ()).after taken (same.trans same2) step ?_ ?_ ?_ ?_, ⟨?_, ?_, ?_⟩, ?_, b,
    held, first, last, new.since since⟩
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨((off.mono frame64).mono_right bounds).symm, by region⟩
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨.inl ⟨(P, 200), by simp [poolIdle], bounds⟩, .inl ⟨_, .head _, low⟩⟩
  · rv_fact
  · rv_keeps
  all_goals rv_fact

set_option maxRecDepth 65536 in
/-- The new chunk `b` gets into the list of chunks. -/
theorem arrayLink (site : ArraySite p lib H P cells free rest links chunks cell n r m)
    (few : n ≤ 18) (frame : ArrayFrame p lib H cell (poolIdle P free rest links) 5 r u m heap)
    (work : ArrayWork P cell n u) (u9 : u 9 = BitVec.ofNat 64 (8 * n))
    (pooled : PoolHeld p H P cells free' (b, 262144) links ((b, 262144) :: chunks) heap)
    (first : readLE heap (P + 184#64) 8 = b)
    (last : readLE heap (P + 192#64) 8 = b + 262144#64) (new : Unused H m (b, 262144)) :
    Leads p lib ⟨coreRV64AllocateBucketsBase + 186#64, u, heap⟩
      (Reached (coreRV64AllocateBucketsBase + 138#64)
        (ArrayEnd p lib H P cells free rest links chunks cell n r m)) := by
  have taken := site.stackTaken
  have stack := site.stack
  have off := site.stackOff _ (.head _)
  obtain ⟨u8, u18, u19⟩ := work
  obtain ⟨setting, u2, kept, saved, sg, since⟩ := id frame
  have object := pooled.object
  have cost : arrayCost n = 6 := ite_eq_left few
  have room : ∃ k, H.room heap (k + units 24) := by
    obtain ⟨k, all⟩ := site.room
    rw [cost] at all
    exact ⟨k, since.room _ (by rwa [Nat.add_assoc])⟩
  replace frame := fun _ : Unit => frame
  have heaps := setting.heaps
  obtain ⟨-, -, -, guard, guardFixed, keep, _⟩ := id setting.host
  have low : Part (r 2 - 64#64 - 4096#64, 4096) (r 2 - 4160#64, 4160) := by region
  obtain ⟨y, tail⟩ : ∃ y, readLE heap (P + 16#64) 8 = y := ⟨_, rfl⟩
  obtain ⟨own, mine, gap, inside⟩ := pooled.last tail
  have tail0 := tail
  have code' := setting.code .allocateBuckets
  rv_run code' 138
  rv_heap (leads_new (n := 24) heaps) with q mid same keeps grant
  rename_i still top
  obtain ⟨g, q10⟩ : ∃ g, q 10 = g := ⟨_, rfl⟩
  rw [q10] at grant
  have node := grant_owned grant
  have copy := keeps_copy keeps pooled.taken (by simpa using off.mono low)
  have first : readLE mid (P + 184#64) 8 = b :=
    (read_copied (copy_slice copy (o := 184) (k := 8) (by omega))).trans first
  have last : readLE mid (P + 192#64) 8 = b + 262144#64 :=
    (read_copied (copy_slice copy (o := 192) (k := 8) (by omega))).trans last
  have tail : readLE mid (P + 16#64) 8 = y :=
    (read_copied (copy_slice copy (o := 16) (k := 8) (by omega))).trans tail
  have apart := (unused_grant grant).apart pooled.taken
  have linked := setting.code
  rv_run code' 138
  have sum : P + 8#64 + 8#64 = P + 16#64 := by
    rw [BitVec.add_assoc]
    rfl
  have tail' : readLE (Btcd.RiscV.storeLE 8 mid (g + 16#64) b) (P + 16#64) 8 = y := by
    rv_fact
  rv_call (leads_listHook (q := y) (l := P + 16#64) linked) with w out changes1 back
  rename_i kept' top'
  have apart' : Apart (g, 24) (P + 184#64, 16) := apart.mono_right
      (part_slice (o := 184) (by omega))
  have first' : readLE out (P + 184#64) 8 = b := by rv_fact
  have last' : readLE out (P + 192#64) 8 = b + 262144#64 := by rv_fact
  have old : Changes [(g, 24), (y, 8), (P + 8#64, 24)] mid out := by rv_fact
  clear changes1 first last
  rv_run code' 138
  refine leads_pause (known := fun fin => Changes [(g, 24), (y, 8), (P + 8#64, 24)] mid fin ∧
    readLE fin (P + 184#64) 8 = b ∧ readLE fin (P + 192#64) 8 = b + 262144#64 ∧
    readLE fin (P + 16#64) 8 = g) ?_ ?_
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> rv_fact
  rintro fin ⟨changes, first, last, tail⟩
  have middle : Part (P + 8#64, 24) (P, 200) := part_slice (o := 8) (by omega)
  have stackOff : ∀ f ∈ poolParts P links ((b, 262144) :: chunks),
      Apart (r 2 - 4160#64, 4160) f := fun f mem => by
    rcases List.mem_cons.mp (List.perm_middle (l₁ := (P, 200) :: links) |>.mem_iff.mp mem)
      with rfl | mem
    · exact (new.apart taken).symm
    · exact site.stackOff f mem
  obtain ⟨linked, step, same2, fresh⟩ := pooled.linked
    (fun f mem => (stackOff f mem).mono low) grant tail0 changes tail
  have frame64 : Part (r 2 - 64#64, 64) (r 2 - 4160#64, 4160) := by region
  have away : Apart (y, 8) (r 2 - 64#64, 64) := by
    obtain ⟨c, mem, part⟩ := inside
    rcases List.mem_cons.mp mem with rfl | mem
    · exact (((off.mono frame64).mono_right middle).mono_right part).symm
    · exact (((site.stackOff c (by simp [poolParts, mem])).mono frame64).mono_right part).symm
  refine reached ⟨(frame ()).after taken (same.trans same2) step ?_ ?_ ?_ ?_, ⟨?_, ?_, ?_⟩, ?_,
    (b, 262144), _, _, _, ?_, by dsimp only; omega, ⟨linked, first, last⟩,
    spread_refill new (fresh.since since), .inr new⟩
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨((off.mono frame64).mono_right middle).symm, away, by region⟩
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    refine ⟨.inl ⟨(P, 200), by simp [poolIdle], middle⟩, .inl ?_, .inl ⟨_, .head _, low⟩⟩
    obtain ⟨c, mem, part⟩ := inside
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨(P, 200), by simp [poolIdle], part.trans middle⟩
    · exact ⟨c, by simp [poolIdle, mem], part⟩
  · rv_fact
  · rv_keeps
  all_goals rv_fact

end BtcLean.Impl.ISA.RV64.Chain
