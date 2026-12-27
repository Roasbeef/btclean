import BtcLean.Impl.ISA.BlockImages.CoreBlockAMD64
import BtcLean.Impl.ISA.RV64.Chain.StringOf
import BtcLean.Impl.ISA.X86.Chain.OutsideCalls
import BtcLean.Impl.ISA.X86.Chain.TextLength

/-!
  # Building a string from a text constant in Core on x86-64

  The constructor of `std::string` asks for the length of the text, requests a
  block for more than 15 bytes, and copies the text.

  Checked claims:
  * `leads_stringOf`: the object at RDI is a string with the length of the text
    at RSI.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {m heap : Memory}
  {r u : Nat → Word} {f g : Flags} {fs d : Word} {n : Nat}

/-- The registers and the memory after the prologue. -/
private structure Frame (p : Permissions) (fs : Word) (r : Nat → Word) (m : Memory)
    (u : Nat → Word) (heap : Memory) : Prop where
  code : Linked p CoreBlockAMD64.image heap
  u4 : u 4 = r 4 - 56#64
  u5 : u 5 = r 7
  u12 : u 12 = r 6
  kept : Keeps [14, 15] u r
  forward : Forward u
  link : readLE heap (r 4) 8 = readLE m (r 4) 8
  s13 : readLE heap (r 4 - 8#64) 8 = r 13
  s12 : readLE heap (r 4 - 16#64) 8 = r 12
  s5 : readLE heap (r 4 - 24#64) 8 = r 5
  s3 : readLE heap (r 4 - 32#64) 8 = r 3
  sg : readLE heap (r 4 - 48#64) 8 = readLE heap (fs + 40#64) 8

/-- The function has built the string. -/
private abbrev Built (H : Heap (UserData p)) (n : Nat) (r : Nat → Word) (f : Flags) (m : Memory)
    (fs : Word) : State → Prop :=
  Handed H ⟨coreAMD64StringOfBase, r, f, m, fs⟩ [(r 7, 32), (r 4 - 4168#64, 4168)] fun _ heap =>
    Since H [] [(r 7, 32), (r 4 - 4168#64, 4168)] (units (n + 1)) m heap ∧
    ∃ bs, StringAt (user p) H (r 7) n bs heap ∧ ∀ b ∈ bs, Unused H m b

section
variable (host : Host p lib fs) (link : Canonical (readLE m (r 4) 8))
  (stack : Owned (reads p) (writes p) 16 (r 4 - 4168#64, 4168)) (top : Shown (reads p) 8 (r 4, 8))
  (object : Owned (reads p) (writes p) 8 (r 7, 32)) (stackTaken : H.Owned m (r 4 - 4168#64) 4176)
  (taken : H.Owned m (r 7) 32) (gap : Apart (r 4 - 4168#64, 4176) (r 7, 32))

include host link stack top object stackTaken taken gap

set_option maxRecDepth 65536 in
/-- The length and the zero byte. -/
private theorem finish (frame : Frame p fs r m u heap) (u3 : u 3 = BitVec.ofNat 64 n)
    (u13 : u 13 = d) (place : Storing (user p) H (r 7) (r 4 - 4168#64, 4168) n (units (n + 1)) d
      m heap) (off : Apart (r 4, 8) (d, n + 1)) :
    Leads p lib ⟨coreAMD64StringOfBase + 76#64, u, g, heap, fs⟩ (Built H n r f m fs) := by
  have low : Part (r 4 - 4168#64, 4168) (r 4 - 4168#64, 4176) := .head (by decide)
  obtain ⟨guard, guardFixed, keep, _, _⟩ := host
  obtain ⟨code, u4, u5, u12, kept, forward, back, s13, s12, s5, s3, sg⟩ := frame
  have code' := code .stringOf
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
/-- The copy of the text by `memcpy`. -/
private theorem copy (frame : Frame p fs r m u heap) (u3 : u 3 = BitVec.ofNat 64 n)
    (u13 : u 13 = d) (place : Storing (user p) H (r 7) (r 4 - 4168#64, 4168) n (units (n + 1)) d
      m heap) (off : Apart (r 4, 8) (d, n + 1)) (text : TextAt (user p) (r 6) n heap)
    (small : n + 1 ≤ largeLimit) :
    Leads p lib ⟨coreAMD64StringOfBase + 156#64, u, g, heap, fs⟩ (Built H n r f m fs) := by
  have final := fun u g heap => finish (u := u) (g := g) (heap := heap) (d := d) (f := f) (n := n)
    host link stack top object stackTaken taken gap
  obtain ⟨guard, guardFixed, keep, bytes, _⟩ := host
  obtain ⟨code, u4, u5, u12, kept, forward, back, s13, s12, s5, s3, sg⟩ := frame
  have code' := code .stringOf
  have own : Owned (reads p) (writes p) 1 (d, n + 1) := place.own object
  have low := gap.mono (.head (by decide) : Part (r 4 - 4168#64, 4168) _)
  have gapText := place.clear (stackTaken.head 4168 (by decide)) low
  have behind := place.behind
  have part : Part (d, n) (d, n + 1) := .head (by omega)
  have dst := owned_slice own (o := 0) (k := n) (by omega)
  rw [BitVec.add_zero] at dst
  have src : Shown (reads p) 1 (r 6, n) := by
    have := shown_slice text.given.shown (o := 0) (k := n) (by omega)
    rwa [BitVec.add_zero] at this
  have fixed : Apart (d, n) (r 6, n) :=
    apart_fixed text.given.fixed own.write (.head (by omega)) (.head (by omega))
  have gapSource : Apart (r 4 - 4168#64, 4168) (r 6, n) :=
    apart_fixed text.given.fixed stack.write .refl (.head (by omega))
  have gapHere := gapText.mono_right part
  have offHere := off.mono_right part
  have guardHere : Apart (d, n) (fs + 40#64, 8) := apart_fixed guardFixed dst.write .refl .refl
  have small' : n < 2 ^ 64 := by
    unfold largeLimit at small
    omega
  have ptr := place.ptr low
  x_run code'
  x_call (leads_copy (n := n) (al := 1) (be := 1) bytes) with q out changes ⟨_, _⟩
  have ptrHere : Apart (d, n) (r 7, 8) := (behind.mono part).mono_right (by region)
  have next : Changes [(d, n), (r 4 - 4168#64, 4168)] heap out := by region
  have code' := code .stringOf
  x_run code' 76
  refine final _ _ _ ?_ ?_ ?_ (place.write next (by omega) .refl) off
  · constructor <;> x_fact
  · x_fact
  · x_fact

set_option maxRecDepth 65536 in
/-- The request for a block. -/
private theorem request (cover : lib.Covers (heapLibrary (native H)))
    (frame : Frame p fs r m u heap) (u3 : u 3 = BitVec.ofNat 64 n) (u0 : u 0 = BitVec.ofNat 64 n)
    (old : Changes [(r 7, 32), (r 4 - 4168#64, 4168)] m heap)
    (text : TextAt (user p) (r 6) n heap) (small : n + 1 ≤ largeLimit)
    (room : ∃ k, H.room m (k + units (n + 1))) :
    Leads p lib ⟨coreAMD64StringOfBase + 136#64, u, g, heap, fs⟩ (Built H n r f m fs) := by
  have store := fun d u g heap => copy (u := u) (g := g) (heap := heap) (d := d) (f := f) (n := n)
    host link stack top object stackTaken taken gap
  have low := gap.mono (.head (by decide) : Part (r 4 - 4168#64, 4168) _)
  have ownAll : ∀ q ∈ [(r 7, 32), (r 4 - 4168#64, 4168)], H.Owned m q.1 q.2 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨taken, stackTaken.head 4168 (by decide)⟩
  obtain ⟨guard, guardFixed, keep, bytes, _⟩ := host
  obtain ⟨code, u4, u5, u12, kept, forward, back, s13, s12, s5, s3, sg⟩ := frame
  have code' := code .stringOf
  x_run code'
  rw [show BitVec.ofNat 64 n + 1#64 = BitVec.ofNat 64 (n + 1) from (BitVec.ofNat_add ..).symm]
  refine leads_have (fun mid => Changes [(r 7, 32), (r 4 - 4168#64, 4168)] m mid) (by region)
    fun before => ?_
  have since := Since.changes (H := H) before ownAll
  have room := since.left (d := units (n + 1)) (by simpa using room)
  have pos : 0 < n + 1 := Nat.succ_pos n
  x_heap (leads_new (n := n + 1) cover) with q out same keeps grant
  obtain ⟨d, q0⟩ : ∃ d, q 0 = d := ⟨_, rfl⟩
  rw [q0] at grant
  have slots := (Since.grant grant).copy
    (taken_part (since.owned stackTaken) (by region : Part (r 4 - 56#64, 64) _))
    (by simpa using by region)
  have still := fixed_copy (p := user p) same guardFixed
  have off : Apart (r 4, 8) (d, n + 1) :=
    (((unused_grant grant).since since).apart (taken_part stackTaken (by region))).symm
  have code' := code .stringOf
  x_run code' 156
  refine leads_have (fun fin => Storing (user p) H (r 7) (r 4 - 4168#64, 4168) n (units (n + 1)) d
    m fin) (.block since grant (by region) taken (by region) (le_refl _) small (by x_fact)
      (by x_fact)) fun place => ?_
  refine store _ _ _ _ ?_ ?_ ?_ place off text small
  · constructor <;> x_fact
  · x_fact
  · x_fact

set_option maxRecDepth 65536 in
/-- The constructor of `std::string` stores the text RSI in the object RDI. -/
theorem leads_stringOf (code : Linked p CoreBlockAMD64.image m)
    (cover : lib.Covers (heapLibrary (native H))) (texts : lib.Covers (textLibrary p))
    (df : Forward r) (text : TextAt (user p) (r 6) n m) (small : n + 1 ≤ largeLimit)
    (room : ∃ k, H.room m (k + units (n + 1))) :
    Leads p lib ⟨coreAMD64StringOfBase, r, f, m, fs⟩ (Built H n r f m fs) := by
  have final := fun u g heap => finish (u := u) (g := g) (heap := heap) (d := r 7 + 16#64) (f := f)
    (n := n) host link stack top object stackTaken taken gap
  have store := fun d u g heap => copy (u := u) (g := g) (heap := heap) (d := d) (f := f) (n := n)
    host link stack top object stackTaken taken gap
  have block := fun u g heap => request (u := u) (g := g) (heap := heap) (f := f) (n := n)
    host link stack top object stackTaken taken gap cover
  have low := gap.mono (.head (by decide) : Part (r 4 - 4168#64, 4168) _)
  have ownAll : ∀ q ∈ [(r 7, 32), (r 4 - 4168#64, 4168)], H.Owned m q.1 q.2 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨taken, stackTaken.head 4168 (by decide)⟩
  obtain ⟨guard, guardFixed, keep, bytes, _⟩ := host
  have fixed : Apart (r 4 - 4168#64, 4168) (r 6, n + 1) :=
    apart_fixed text.given.fixed stack.write .refl .refl
  have limit := small
  unfold largeLimit at limit
  have code' := code .stringOf
  x_run code'
  refine leads_branch (fun yes => absurd yes text.nonzero) fun _ => ?_
  x_run code'
  x_call (leads_length (n := n) texts) with q heap changes result
  have old : Changes [(r 7, 32), (r 4 - 4168#64, 4168)] m heap := by region
  have since : Since H [] [(r 7, 32), (r 4 - 4168#64, 4168)] 0 m heap := .changes old ownAll
  have code' := code .stringOf
  x_run code' 76 120 136 156
  rw [toNat_small (by omega)]
  refine leads_branch (fun long => ?_) fun short => ?_
  · refine block _ _ _ ?_ ?_ ?_ old text small room
    · constructor <;> x_fact
    · x_fact
    · x_fact
  · have place := Storing.short (since.less (Nat.zero_le (units (n + 1)))) (by omega : n ≤ 15)
      (by x_fact)
    have off : Apart (r 4, 8) (r 7 + 16#64, n + 1) :=
      (gap.mono (by region)).mono_right (part_slice (o := 16) (by omega))
    x_run code' 76 120 136 156
    refine leads_branch (fun single => ?_) fun more => ?_
    · obtain rfl : n = 1 := by
        have := congrArg BitVec.toNat single
        rwa [toNat_small (by omega)] at this
      have src : Shown (reads p) 1 (r 6, 1) := by
        simpa using shown_slice text.given.shown (o := 0) (k := 1) (by omega)
      have fixed : Fixed (writes p) (r 6, 1) := text.given.fixed.part (.head (by omega))
      x_run code' 76
      refine final _ _ _ ?_ ?_ ?_ (place.write (k := 1) (q := (r 4 - 4168#64, 4168)) ?_
        (by decide) .refl) off
      · constructor <;> x_fact
      · x_fact
      · x_fact
      · region
    · x_run code' 76 156
      refine leads_branch (fun none => ?_) fun some => ?_
      · refine final _ _ _ ?_ ?_ ?_ place off
        · constructor <;> x_fact
        · x_fact
        · x_fact
      · refine store _ _ _ _ ?_ ?_ ?_ place off text small
        · constructor <;> x_fact
        · x_fact
        · x_fact

end

end BtcLean.Impl.ISA.X86.Chain
