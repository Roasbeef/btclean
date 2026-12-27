import BtcLean.Impl.ISA.BlockImages.CoreBlockAMD64
import BtcLean.Impl.ISA.RV64.Chain.StringAssign
import BtcLean.Impl.ISA.X86.Chain.OutsideCalls

/-!
  # Assigning a string in Core on x86-64

  `_M_assign` copies one string over another. In the reject paths the old
  string is always empty and has its place inside the object. A text of more
  than 15 bytes gets a block of the heap.

  Checked claims:
  * `leads_assign`: the object at RDI becomes a string of the same length.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {m heap : Memory}
  {r u : Nat → Word} {f g : Flags} {fs d : Word} {n cap : Nat}

/-- The registers and the memory after the prologue. -/
private structure Frame (p : Permissions) (fs : Word) (n : Nat) (r : Nat → Word) (m : Memory)
    (u : Nat → Word) (heap : Memory) : Prop where
  code : Linked p CoreBlockAMD64.image heap
  u3 : u 3 = r 7
  u4 : u 4 = r 4 - 72#64
  u5 : u 5 = r 6
  u12 : u 12 = BitVec.ofNat 64 n
  forward : Forward u
  link : readLE heap (r 4) 8 = readLE m (r 4) 8
  s15 : readLE heap (r 4 - 8#64) 8 = r 15
  s14 : readLE heap (r 4 - 16#64) 8 = r 14
  s13 : readLE heap (r 4 - 24#64) 8 = r 13
  s12 : readLE heap (r 4 - 32#64) 8 = r 12
  s5 : readLE heap (r 4 - 40#64) 8 = r 5
  s3 : readLE heap (r 4 - 48#64) 8 = r 3
  sg : readLE heap (r 4 - 64#64) 8 = readLE heap (fs + 40#64) 8

/-- The function has copied the string. -/
private abbrev Assigned (H : Heap (UserData p)) (n : Nat) (r : Nat → Word) (f : Flags)
    (m : Memory) (fs : Word) : State → Prop :=
  Handed H ⟨coreAMD64StringAssignBase, r, f, m, fs⟩ [(r 7, 32), (r 4 - 4184#64, 4184)]
    fun _ heap => Since H [] [(r 7, 32), (r 4 - 4184#64, 4184)] 1 m heap ∧
      ∃ bs, StringAt (user p) H (r 7) n bs heap ∧ ∀ b ∈ bs, Unused H m b

section
variable (host : Host p lib fs) (link : Canonical (readLE m (r 4) 8))
  (stack : Owned (reads p) (writes p) 16 (r 4 - 4184#64, 4184)) (top : Shown (reads p) 8 (r 4, 8))
  (stackTaken : H.Owned m (r 4 - 4184#64) 4192)
  (source : RV64.Chain.Source (user p) H (r 7) (r 6) (r 4 - 4184#64, 4192) n m)

include host link stack top stackTaken source

set_option maxRecDepth 65536 in
/-- The length and the zero byte. -/
private theorem finish (frame : Frame p fs n r m u heap) (u13 : u 13 = d)
    (place : Storing (user p) H (r 7) (r 4 - 4184#64, 4184) n 1 d m heap)
    (off : Apart (r 4, 8) (d, n + 1)) :
    Leads p lib ⟨coreAMD64StringAssignBase + 79#64, u, g, heap, fs⟩ (Assigned H n r f m fs) := by
  obtain ⟨object, taken, gap, _, _, _, _, _, _, small, _⟩ := source
  replace object : Owned (reads p) (writes p) 8 (r 7, 32) := object
  have low : Part (r 4 - 4184#64, 4184) (r 4 - 4184#64, 4192) := .head (by decide)
  obtain ⟨guard, guardFixed, keep, _, _⟩ := host
  obtain ⟨code, u3, u4, u5, u12, forward, back, s15, s14, s13, s12, s5, s3, sg⟩ := frame
  have code' := code .stringAssign
  have own : Owned (reads p) (writes p) 1 (d, n + 1) := place.own object
  have gapText := place.clear (taken_part stackTaken low) (gap.mono low)
  have behind := place.behind
  have byte := owned_slice own (o := n) (k := 1) (by omega)
  have part : Part (d + BitVec.ofNat 64 n, 1) (d, n + 1) := part_slice (by omega)
  have gapByte := gapText.mono_right part
  have offByte := off.mono_right part
  have guardByte : Apart (d + BitVec.ofNat 64 n, 1) (fs + 40#64, 8) :=
    apart_fixed guardFixed byte.write .refl .refl
  have behindByte : Apart (d + BitVec.ofNat 64 n, 1) (r 7 + 8#64, 8) :=
    (behind.mono part).mono_right (by region)
  x_run code'
  x_run code'
  refine leads_pause (known := fun fin => Changes [(r 7 + 8#64, 8),
    (d + BitVec.ofNat 64 n, 1)] heap fin ∧ readLE fin (r 7 + 8#64) 8 = BitVec.ofNat 64 n)
    ⟨by region, by x_fact⟩ ?_
  rintro fin ⟨stores, size⟩
  obtain ⟨since, string⟩ := place.finish taken (taken_part stackTaken low) (gap.mono low)
    stores size
  exact handed_back (by x_fact) (by x_fact) (by x_keeps) (by x_side) since.keeps ⟨since, string⟩

set_option maxRecDepth 65536 in
/-- The copy of the text. -/
private theorem copy (frame : Frame p fs n r m u heap) (u13 : u 13 = d) (some : 0 < n)
    (place : Storing (user p) H (r 7) (r 4 - 4184#64, 4184) n 1 d m heap)
    (off : Apart (r 4, 8) (d, n + 1)) :
    Leads p lib ⟨coreAMD64StringAssignBase + 193#64, u, g, heap, fs⟩
      (Assigned H n r f m fs) := by
  have final := fun u g heap => finish (u := u) (g := g) (heap := heap) (d := d) (f := f) (n := n)
    host link stack top stackTaken source
  obtain ⟨e, ePtr, eSize, eOwn, eTaken, eStack, eObject⟩ := source.text
  obtain ⟨object, taken, gap, _, sourceOwn, sourceTaken, sourceGap, apart, _, small, _⟩ := source
  replace object : Owned (reads p) (writes p) 8 (r 7, 32) := object
  replace sourceOwn : Owned (reads p) (writes p) 8 (r 6, 32) := sourceOwn
  replace eOwn : Owned (reads p) (writes p) 1 (e, n + 1) := eOwn
  have low : Part (r 4 - 4184#64, 4184) (r 4 - 4184#64, 4192) := .head (by decide)
  obtain ⟨guard, guardFixed, keep, bytes, _⟩ := host
  obtain ⟨code, u3, u4, u5, u12, forward, back, s15, s14, s13, s12, s5, s3, sg⟩ := frame
  have code' := code .stringAssign
  have own : Owned (reads p) (writes p) 1 (d, n + 1) := place.own object
  have gapText := place.clear (taken_part stackTaken low) (gap.mono low)
  have part : Part (d, n) (d, n + 1) := .head (by omega)
  have ptr := place.ptr (gap.mono low)
  have ePtr : readLE heap (r 6) 8 = e := by
    have := place.copy sourceTaken apart (sourceGap.mono low)
    x_fact
  have eApart := ((place.clear eTaken eObject.symm).symm.mono part).mono_right
    (.head (by omega) : Part (e, n) (e, n + 1))
  have eGap := eStack.mono_right (.head (by omega) : Part (e, n) (e, n + 1))
  have dst := owned_slice own (o := 0) (k := n) (by omega)
  have src := shown_slice eOwn.toShown (o := 0) (k := n) (by omega)
  rw [BitVec.add_zero] at dst src
  have ptrHere := (place.behind.mono part).mono_right (.head (by decide : 8 ≤ 16))
  have gapHere := gapText.mono_right part
  have offHere := off.mono_right part
  have guardHere : Apart (d, n) (fs + 40#64, 8) := apart_fixed guardFixed dst.write .refl .refl
  x_run code'
  refine leads_branch (fun single => ?_) fun more => ?_
  · obtain rfl : n = 1 := by
      have := congrArg BitVec.toNat single
      rwa [toNat_small (by omega)] at this
    x_run code' 79
    refine final _ _ _ ?_ ?_ (place.write (k := 1) (q := (r 4 - 4184#64, 4184)) ?_
      (by decide) .refl) off
    · constructor <;> x_fact
    · x_fact
    · region
  · have wide : n < 2 ^ 64 := by omega
    x_run code' 79
    x_call (leads_copy (n := n) (al := 1) (be := 1) bytes) with q out changes ⟨_, _⟩
    have next : Changes [(d, n), (r 4 - 4184#64, 4184)] heap out := by region
    have code' := code .stringAssign
    x_run code' 79
    refine final _ _ _ ?_ ?_ (place.write next (by omega) .refl) off
    · constructor <;> x_fact
    · x_fact

set_option maxRecDepth 65536 in
/-- The request for a block. -/
private theorem request (cover : lib.Covers (heapLibrary (native H)))
    (frame : Frame p fs n r m u heap) (u14 : u 14 = BitVec.ofNat 64 cap)
    (u15 : u 15 = r 7 + 16#64) (some : 0 < n) (fit : n ≤ cap) (few : cap + 1 ≤ 57344)
    (old : Changes [(r 7, 32), (r 4 - 4184#64, 4184)] m heap)
    (ptr : readLE heap (r 7) 8 = r 7 + 16#64) :
    Leads p lib ⟨coreAMD64StringAssignBase + 148#64, u, g, heap, fs⟩
      (Assigned H n r f m fs) := by
  have store := fun d u g heap => copy (u := u) (g := g) (heap := heap) (d := d) (f := f) (n := n)
    host link stack top stackTaken source
  obtain ⟨object, taken, gap, _, _, _, _, _, _, small, room⟩ := source
  replace object : Owned (reads p) (writes p) 8 (r 7, 32) := object
  have low : Part (r 4 - 4184#64, 4184) (r 4 - 4184#64, 4192) := .head (by decide)
  have ownAll : ∀ q ∈ [(r 7, 32), (r 4 - 4184#64, 4184)], H.Owned m q.1 q.2 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨taken, taken_part stackTaken low⟩
  obtain ⟨guard, guardFixed, keep, bytes, _⟩ := host
  obtain ⟨code, u3, u4, u5, u12, forward, back, s15, s14, s13, s12, s5, s3, sg⟩ := frame
  have one := units_one few
  have limit : cap + 1 ≤ largeLimit := by
    unfold largeLimit
    omega
  have code' := code .stringAssign
  x_run code'
  rw [show BitVec.ofNat 64 cap + 1#64 = BitVec.ofNat 64 (cap + 1) from (BitVec.ofNat_add ..).symm]
  rw [toInt_small (by omega)]
  refine leads_branch (fun yes => absurd yes (by omega)) fun _ => ?_
  x_run code'
  refine leads_have (fun mid => Changes [(r 7, 32), (r 4 - 4184#64, 4184)] m mid) (by region)
    fun before => ?_
  have since := Since.changes (H := H) before ownAll
  have room := since.left (d := units (cap + 1)) (by rw [one]; simpa using room)
  have pos : 0 < cap + 1 := Nat.succ_pos cap
  x_heap (leads_new (n := cap + 1) cover) with q out same keeps grant
  obtain ⟨d, q0⟩ : ∃ d, q 0 = d := ⟨_, rfl⟩
  rw [q0] at grant
  have step := Since.grant grant
  have slots := step.copy
    (taken_part (since.owned stackTaken) (by region : Part (r 4 - 72#64, 80) _))
    (by simpa using by region)
  have still := fixed_copy (p := user p) same guardFixed
  have kept := step.copy (since.owned taken) (by simpa using by region)
  have off : Apart (r 4, 8) (d, n + 1) :=
    ((((unused_grant grant).since since).apart (taken_part stackTaken (by region))).mono
      (.head (by omega))).symm
  have code' := code .stringAssign
  x_run code' 193
  x_run code' 193
  refine leads_have (fun fin => Storing (user p) H (r 7) (r 4 - 4184#64, 4184) n
    (units (cap + 1)) d m fin) (.block since grant (by region) taken (by region) fit limit
      (by x_fact) (by x_fact)) fun place => ?_
  rw [one] at place
  refine store _ _ _ _ ?_ ?_ some place off
  · constructor <;> x_fact
  · x_fact

set_option maxRecDepth 65536 in
/-- `_M_assign` copies the string RSI over the empty string RDI. -/
theorem leads_assign (code : Linked p CoreBlockAMD64.image m)
    (cover : lib.Covers (heapLibrary (native H))) (df : Forward r) :
    Leads p lib ⟨coreAMD64StringAssignBase, r, f, m, fs⟩ (Assigned H n r f m fs) := by
  have final := fun d u g heap => finish (u := u) (g := g) (heap := heap) (d := d) (f := f)
    (n := n) host link stack top stackTaken source
  have store := fun d u g heap => copy (u := u) (g := g) (heap := heap) (d := d) (f := f) (n := n)
    host link stack top stackTaken source
  have block := fun cap u g heap => request (u := u) (g := g) (heap := heap) (f := f) (n := n)
    (cap := cap) host link stack top stackTaken source cover
  obtain ⟨e, ePtr, eSize, eOwn, eTaken, eStack, eObject⟩ := source.text
  obtain ⟨object, taken, gap, empty, sourceOwn, sourceTaken, sourceGap, apart, _, small, room⟩ :=
    source
  replace object : Owned (reads p) (writes p) 8 (r 7, 32) := object
  replace sourceOwn : Owned (reads p) (writes p) 8 (r 6, 32) := sourceOwn
  have low : Part (r 4 - 4184#64, 4184) (r 4 - 4184#64, 4192) := .head (by decide)
  have ownAll : ∀ q ∈ [(r 7, 32), (r 4 - 4184#64, 4184)], H.Owned m q.1 q.2 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨taken, taken_part stackTaken low⟩
  obtain ⟨guard, guardFixed, keep, bytes, _⟩ := host
  have ne : r 7 ≠ r 6 := fun eq => apart (r 7) (by
    rw [Hits, BitVec.sub_self]
    change 0 < 32
    decide) (by
    rw [Hits, eq, BitVec.sub_self]
    change 0 < 32
    decide)
  have code' := code .stringAssign
  x_run code'
  refine leads_branch (fun yes => absurd yes ne) fun _ => ?_
  x_run code'
  x_run code' 128 193 79 148
  rw [toNat_small (by omega)]
  refine leads_have (fun mid => Changes [(r 7, 32), (r 4 - 4184#64, 4184)] m mid) (by region)
    fun before => ?_
  have since := Since.changes (H := H) before ownAll
  refine leads_branch (fun long => ?_) fun short => ?_
  · x_run code'
    rw [toInt_small (by omega)]
    refine leads_branch (fun yes => absurd yes (by omega)) fun _ => ?_
    x_run code' 148
    rw [toNat_small (by omega)]
    refine leads_branch (fun few => ?_) fun many => ?_
    · x_run code' 148
      refine block 30 _ _ _ ?_ ?_ ?_ (by omega) (by omega) (by decide) before ?_
      · constructor <;> x_fact
      all_goals x_fact
    · x_run code' 148
      refine block n _ _ _ ?_ ?_ ?_ (by omega) (le_refl _) small before ?_
      · constructor <;> x_fact
      all_goals x_fact
  · have off : Apart (r 4, 8) (r 7 + 16#64, n + 1) :=
      (gap.mono (by region)).mono_right (part_slice (o := 16) (by omega))
    have place := Storing.short (since.less (Nat.zero_le 1)) (by omega : n ≤ 15) (by x_fact)
    x_run code' 193 79
    refine leads_branch (fun none => ?_) fun some => ?_
    · refine final _ _ _ _ ?_ ?_ place off
      · constructor <;> x_fact
      · x_fact
    · refine store _ _ _ _ ?_ ?_ ?_ place off
      · constructor <;> x_fact
      · x_fact
      · exact Nat.pos_of_ne_zero fun zero => some (by rw [zero])

end

end BtcLean.Impl.ISA.X86.Chain
