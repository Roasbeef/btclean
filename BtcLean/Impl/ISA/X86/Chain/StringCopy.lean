import BtcLean.Impl.ISA.BlockImages.CoreBlockAMD64
import BtcLean.Impl.ISA.RV64.Chain.StringCopy
import BtcLean.Impl.ISA.X86.Chain.StringCopy.CopySite

/-!
  # Copying a string in Core on x86-64

  The copy constructor of `std::string` requests a block for a text of more than 15
  bytes and copies the text.

  Checked claims:
  * `leads_stringCopy`: the object at RDI becomes a string of the same length.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain hiding CopySite Handed Source
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {m heap : Memory}
  {r u : Nat → Word} {f g : Flags} {fs d e : Word} {n : Nat}

/-- The text of the source. -/
theorem CopySite.text (h : CopySite p H n r m) : ∃ e, readLE m (r 6) 8 = e ∧
    readLE m (r 6 + 8#64) 8 = BitVec.ofNat 64 n ∧ Owned (reads p) (writes p) 1 (e, n + 1) ∧
    H.Owned m e (n + 1) ∧ Apart (r 4 - 4152#64, 4160) (e, n + 1) ∧
    Apart (r 7, 32) (e, n + 1) := by
  obtain ⟨bs, ⟨size, e, ptr, place⟩, away⟩ := h.string
  refine ⟨e, ptr, size, place.own h.source, place.taken h.sourceTaken, ?_⟩
  rcases place with ⟨_, short, rfl⟩ | ⟨cap, rfl, fit, _⟩
  · have part : Part (r 6 + 16#64, n + 1) (r 6, 32) := part_slice (o := 16) (by omega)
    exact ⟨h.sourceGap.mono_right part, h.apart.mono_right part⟩
  · have part : Part (e, n + 1) (e, cap + 1) := .head (by omega)
    obtain ⟨one, two⟩ := away _ (.head _)
    exact ⟨one.mono_right part, two.mono_right part⟩

/-- The registers and the memory after the prologue. -/
private structure Frame (p : Permissions) (fs : Word) (n : Nat) (r : Nat → Word) (m : Memory)
    (u : Nat → Word) (heap : Memory) : Prop where
  code : Linked p CoreBlockAMD64.image heap
  u3 : u 3 = r 7
  u4 : u 4 = r 4 - 40#64
  u5 : u 5 = BitVec.ofNat 64 n
  kept : Keeps [13, 14, 15] u r
  forward : Forward u
  link : readLE heap (r 4) 8 = readLE m (r 4) 8
  s12 : readLE heap (r 4 - 8#64) 8 = r 12
  s5 : readLE heap (r 4 - 16#64) 8 = r 5
  s3 : readLE heap (r 4 - 24#64) 8 = r 3
  sg : readLE heap (r 4 - 32#64) 8 = readLE heap (fs + 40#64) 8

/-- The function has copied the string. -/
abbrev StringCopied (H : Heap (UserData p)) (n : Nat) (r : Nat → Word) (f : Flags) (m : Memory)
    (fs : Word) : State → Prop :=
  Handed H ⟨coreAMD64StringCopyBase, r, f, m, fs⟩ [(r 7, 32), (r 4 - 4152#64, 4152)] fun _ heap =>
    Since H [] [(r 7, 32), (r 4 - 4152#64, 4152)] 1 m heap ∧
    ∃ bs, StringAt (user p) H (r 7) n bs heap ∧ ∀ b ∈ bs, Unused H m b

section
variable (host : Host p lib fs) (site : CopySite p H n r m)

include host site

set_option maxRecDepth 65536 in
/-- The length and the zero byte. -/
private theorem finish (frame : Frame p fs n r m u heap) (u7 : u 7 = d)
    (place : Storing (user p) H (r 7) (r 4 - 4152#64, 4152) n 1 d m heap)
    (off : Apart (r 4, 8) (d, n + 1)) :
    Leads p lib ⟨coreAMD64StringCopyBase + 65#64, u, g, heap, fs⟩ (StringCopied H n r f m fs) := by
  obtain ⟨link, _, stack, top, stackTaken, object, taken, gap, _, _, _, _, _, small, _⟩ := site
  have low : Part (r 4 - 4152#64, 4152) (r 4 - 4152#64, 4160) := .head (by decide)
  obtain ⟨guard, guardFixed, keep, _, _⟩ := host
  obtain ⟨code, u3, u4, u5, kept, forward, back, s12, s5, s3, sg⟩ := frame
  have code' := code .stringCopy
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
/-- The copy of the text by `memcpy`. The two copies of the call are at the offsets 115 and
163. -/
private theorem copy {o : Word} (at_ : o = 115#64 ∨ o = 163#64) (frame : Frame p fs n r m u heap)
    (u7 : u 7 = d) (u6 : u 6 = e) (u2 : u 2 = BitVec.ofNat 64 n)
    (place : Storing (user p) H (r 7) (r 4 - 4152#64, 4152) n 1 d m heap)
    (off : Apart (r 4, 8) (d, n + 1)) (own : Owned (reads p) (writes p) 1 (e, n + 1))
    (used : H.Owned m e (n + 1)) (sourceGap : Apart (r 4 - 4152#64, 4160) (e, n + 1))
    (apart : Apart (r 7, 32) (e, n + 1)) :
    Leads p lib ⟨coreAMD64StringCopyBase + o, u, g, heap, fs⟩ (StringCopied H n r f m fs) := by
  have final := fun u g heap => finish (u := u) (g := g) (heap := heap) (d := d) (f := f) (n := n)
    host site
  obtain ⟨_, _, stack, top, stackTaken, object, taken, gap, _, _, _, _, _, small, _⟩ := site
  obtain ⟨guard, guardFixed, keep, bytes, _⟩ := host
  obtain ⟨code, u3, u4, u5, kept, forward, back, s12, s5, s3, sg⟩ := frame
  have code' := code .stringCopy
  have mine : Owned (reads p) (writes p) 1 (d, n + 1) := place.own object
  have low := gap.mono (.head (by decide) : Part (r 4 - 4152#64, 4152) _)
  have gapText := place.clear (stackTaken.head 4152 (by decide)) low
  have behind := place.behind
  have part : Part (d, n) (d, n + 1) := .head (by omega)
  have dst := owned_slice mine (o := 0) (k := n) (by omega)
  have src := owned_slice own (o := 0) (k := n) (by omega)
  rw [BitVec.add_zero] at dst src
  have away : Apart (d, n) (e, n) := by
    refine (place.clear used apart.symm).symm.mono part |>.mono_right (.head (by omega))
  have wide : n < 2 ^ 64 := by omega
  have gapSource : Apart (r 4 - 4152#64, 4152) (e, n) :=
    (sourceGap.mono (.head (by decide))).mono_right (.head (by omega))
  have gapHere := gapText.mono_right part
  have offHere := off.mono_right part
  have guardHere : Apart (d, n) (fs + 40#64, 8) := apart_fixed guardFixed dst.write .refl .refl
  have ptr := place.ptr low
  have ptrHere : Apart (d, n) (r 7, 8) := (behind.mono part).mono_right (by region)
  rcases at_ with rfl | rfl
  all_goals
    x_run code'
    x_call (leads_copy (n := n) (al := 1) (be := 1) bytes) with q out changes ⟨_, _⟩
    have next : Changes [(d, n), (r 4 - 4152#64, 4152)] heap out := by region
    have code' := code .stringCopy
    x_run code' 65
    refine final _ _ _ ?_ ?_ (place.write next (by omega) .refl) off
    · constructor
      case kept => x_keeps
      all_goals x_fact
    · x_fact

set_option maxRecDepth 65536 in
/-- The copy constructor of `std::string` stores a copy of the string RSI in the object RDI. -/
theorem leads_stringCopy (code : Linked p CoreBlockAMD64.image m)
    (cover : lib.Covers (heapLibrary (native H))) :
    Leads p lib ⟨coreAMD64StringCopyBase, r, f, m, fs⟩ (StringCopied H n r f m fs) := by
  have final := fun u g heap => finish (u := u) (g := g) (heap := heap) (d := r 7 + 16#64) (f := f)
    (n := n) host site
  have store := fun o d e u g heap at_ => copy (u := u) (g := g) (heap := heap) (o := o) (d := d)
    (e := e) (f := f) (n := n) host site at_
  obtain ⟨e, ptr, size, own, used, sourceGap, apart⟩ := site.text
  obtain ⟨link, df, stack, top, stackTaken, object, taken, gap, source, sourceTaken, gapObject,
    two, _, small, room⟩ := site
  have low := gap.mono (.head (by decide) : Part (r 4 - 4152#64, 4152) _)
  have ownAll : ∀ q ∈ [(r 7, 32), (r 4 - 4152#64, 4152)], H.Owned m q.1 q.2 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨taken, stackTaken.head 4152 (by decide)⟩
  obtain ⟨guard, guardFixed, keep, bytes, _⟩ := host
  have code' := code .stringCopy
  x_run code' 51 128
  rw [toNat_small (by omega)]
  refine leads_pause (known := fun mid => Changes [(r 7, 32), (r 4 - 4152#64, 4152)] m mid ∧
    Linked p CoreBlockAMD64.image mid ∧ readLE mid (r 4) 8 = readLE m (r 4) 8 ∧
    readLE mid (r 4 - 8#64) 8 = r 12 ∧ readLE mid (r 4 - 16#64) 8 = r 5 ∧
    readLE mid (r 4 - 24#64) 8 = r 3 ∧
    readLE mid (r 4 - 32#64) 8 = readLE mid (fs + 40#64) 8 ∧ readLE mid (r 7) 8 = r 7 + 16#64)
    ⟨by region, by assumption, by x_fact, by x_fact, by x_fact, by x_fact, by x_fact, by x_fact⟩ ?_
  clear code' code link
  rintro mid ⟨old, code, back, s12, s5, s3, sg, ptr'⟩
  have since : Since H [] [(r 7, 32), (r 4 - 4152#64, 4152)] 0 m mid := .changes old ownAll
  have limit : n + 1 ≤ largeLimit := by
    unfold largeLimit
    omega
  have code' := code .stringCopy
  refine leads_branch (fun long => ?_) fun short => ?_
  · x_run code'
    refine leads_branch (fun yes => ?_) fun _ => ?_
    · rw [toInt_small (by omega)] at yes
      omega
    x_run code'
    rw [show BitVec.ofNat 64 n + 1#64 = BitVec.ofNat 64 (n + 1) from (BitVec.ofNat_add ..).symm]
    refine leads_branch (fun yes => ?_) fun _ => ?_
    · rw [toInt_small (by omega)] at yes
      omega
    x_run code'
    refine leads_have (fun mid => Changes [(r 7, 32), (r 4 - 4152#64, 4152)] m mid) (by region)
      fun before => ?_
    clear since
    have since := Since.changes (H := H) before ownAll
    have one : units (n + 1) = 1 := units_one (by omega)
    have room := since.left (d := units (n + 1)) (by simpa [one] using room)
    have pos : 0 < n + 1 := Nat.succ_pos n
    x_heap (leads_new (n := n + 1) cover) with q out same keeps grant
    obtain ⟨d, q0⟩ : ∃ d, q 0 = d := ⟨_, rfl⟩
    rw [q0] at grant
    have slots := (Since.grant grant).copy
      (taken_part (since.owned stackTaken) (by region : Part (r 4 - 40#64, 48) _))
      (by simpa using by region)
    have still := fixed_copy (p := user p) same guardFixed
    have off : Apart (r 4, 8) (d, n + 1) :=
      (((unused_grant grant).since since).apart (taken_part stackTaken (by region))).symm
    have code' := code .stringCopy
    x_run code' 163
    refine leads_have (fun fin => Storing (user p) H (r 7) (r 4 - 4152#64, 4152) n (units (n + 1))
      d m fin) (.block since grant (by region) taken (by region) (le_refl _) limit (by x_fact)
        (by x_fact)) fun place => ?_
    rw [one] at place
    refine store 163#64 _ e _ _ _ (.inr rfl) ?_ ?_ ?_ ?_ place off own used sourceGap apart
    · constructor
      case kept => x_keeps
      all_goals x_fact
    all_goals x_fact
  · have place := Storing.short (since.less (Nat.zero_le 1)) (by omega : n ≤ 15) ptr'
    have off : Apart (r 4, 8) (r 7 + 16#64, n + 1) :=
      (gap.mono (by region)).mono_right (part_slice (o := 16) (by omega))
    x_run code' 65 104
    refine leads_branch (fun single => ?_) fun more => ?_
    · obtain rfl : n = 1 := by
        have := congrArg BitVec.toNat single
        rwa [toNat_small (by omega)] at this
      have src := owned_slice own (o := 0) (k := 1) (by omega)
      rw [BitVec.add_zero] at src
      x_run code' 65
      refine final _ _ _ ?_ ?_ (place.write (k := 1) (q := (r 4 - 4152#64, 4152)) ?_
        (by decide) .refl) off
      · constructor
        case kept => x_keeps
        all_goals x_fact
      · x_fact
      · region
    · x_run code' 65 115
      refine leads_branch (fun none => ?_) fun some => ?_
      · refine final _ _ _ ?_ ?_ place off
        · constructor
          case kept => x_keeps
          all_goals x_fact
        · x_fact
      · x_run code' 115
        refine store 115#64 _ e _ _ _ (.inl rfl) ?_ ?_ ?_ ?_ place off own used sourceGap apart
        · constructor
          case kept => x_keeps
          all_goals x_fact
        all_goals x_fact

end

end BtcLean.Impl.ISA.X86.Chain
