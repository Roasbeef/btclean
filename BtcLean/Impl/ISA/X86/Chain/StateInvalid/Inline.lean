import BtcLean.Impl.ISA.X86.Chain.OutsideCalls
import BtcLean.Impl.ISA.X86.Chain.StateInvalid.Frame

/-!
  # The inlined string assignment of `ValidationState::Invalid` on x86-64

  The code is that of `_M_assign` for an empty string. Both copies of the
  function have it, with different registers and offsets.

  Checked claims:
  * `leads_inline`: the inlined code copies a string into the state.
-/

namespace BtcLean.Impl.ISA.X86.Chain.Invalid

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain hiding Source Handed
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {m0 m heap : Memory}
  {r u : Nat → Word} {g : Flags} {fs a b d : Word} {n cap : Nat} {post : State → Prop}

/-- What follows the inlined code. -/
private abbrev Next (c : InvalidCopy) (p : Permissions) (lib : Library) (H : Heap (UserData p))
    (fs : Word) (n : Nat) (r : Nat → Word) (m0 m : Memory) (post : State → Prop) : Prop :=
  ∀ u g heap, Frame c p fs r m0 u heap →
    Since H [] [(r 7 + slot c, 32), (r 4 - 4280#64, 4280)] 1 m heap →
    (∃ bs, StringAt (user p) H (r 7 + slot c) n bs heap ∧ ∀ b ∈ bs, Unused H m b) →
    Leads p lib ⟨base c + done c, u, g, heap, fs⟩ post

section
variable {c : InvalidCopy} (host : Host p lib fs)
  (stack : Owned (reads p) (writes p) 16 (r 4 - 4280#64, 4280))
  (stackTaken : H.Owned m (r 4 - 4280#64) 4288)
  (source : RV64.Chain.Source (user p) H (r 7 + slot c) b (r 4 - 4280#64, 4288) n m)
  (next : Next c p lib H fs n r m0 m post)

include host stack stackTaken source next

omit stack in
set_option maxRecDepth 65536 in
/-- The length and the zero byte. -/
private theorem finishing (frame : Frame c p fs r m0 u heap) (u12 : u 12 = BitVec.ofNat 64 n)
    (u13 : u 13 = d)
    (place : Storing (user p) H (r 7 + slot c) (r 4 - 4280#64, 4280) n 1 d m heap)
    (off : Apart (r 4, 8) (d, n + 1)) :
    Leads p lib ⟨base c + finish c, u, g, heap, fs⟩ post := by
  obtain ⟨object, taken, gap, _, _, _, _, _, _, small, _⟩ := source
  have low : Part (r 4 - 4280#64, 4280) (r 4 - 4280#64, 4288) := .head (by decide)
  obtain ⟨guard, guardFixed, keep, _, _⟩ := host
  obtain ⟨code, u3, u4, u15, forward, back, s15, s14, s13, s12, s5, s3, sg⟩ := frame
  have own : Owned (reads p) (writes p) 1 (d, n + 1) := place.own object
  have gapText := place.clear (taken_part stackTaken low) (gap.mono low)
  have behind := place.behind
  have byte := owned_slice own (o := n) (k := 1) (by omega)
  have part : Part (d + BitVec.ofNat 64 n, 1) (d, n + 1) := part_slice (by omega)
  have gapByte := gapText.mono_right part
  have offByte := off.mono_right part
  have guardByte : Apart (d + BitVec.ofNat 64 n, 1) (fs + 40#64, 8) :=
    apart_fixed guardFixed byte.write .refl .refl
  have behindByte : Apart (d + BitVec.ofNat 64 n, 1) (r 7 + slot c + 8#64, 8) :=
    (behind.mono part).mono_right (by region)
  have ended : ∀ u g fin,
      Changes [(r 7 + slot c + 8#64, 8), (d + BitVec.ofNat 64 n, 1)] heap fin →
      readLE fin (r 7 + slot c + 8#64) 8 = BitVec.ofNat 64 n → Frame c p fs r m0 u fin →
      Leads p lib ⟨base c + done c, u, g, fin, fs⟩ post := fun u g fin stores size frame =>
    have ⟨since, string⟩ := place.finish taken (taken_part stackTaken low) (gap.mono low) stores
      size
    next u g fin frame since string
  clear place behind
  cases c
  case' block => have code' := code .blockInvalid
  case' tx => have code' := code .txInvalid
  all_goals
    simp only [base, finish, slot, done, size] at *
    replace object : Owned (reads p) (writes p) 8 (_, 32) := object
    x_run code' 104 111
    refine ended _ _ _ (by region) (by x_fact) ?_
    x_frame

set_option maxRecDepth 65536 in
/-- The copy of the text. -/
private theorem copying (frame : Frame c p fs r m0 u heap) (u12 : u 12 = BitVec.ofNat 64 n)
    (u5 : u 5 = b) (u13 : u 13 = d) (some : 0 < n)
    (place : Storing (user p) H (r 7 + slot c) (r 4 - 4280#64, 4280) n 1 d m heap)
    (off : Apart (r 4, 8) (d, n + 1)) :
    Leads p lib ⟨base c + copy c, u, g, heap, fs⟩ post := by
  have final := fun u g heap => finishing (u := u) (g := g) (heap := heap) (d := d)
    host stackTaken source next
  obtain ⟨e, ePtr, eSize, eOwn, eTaken, eStack, eObject⟩ := source.text
  obtain ⟨object, taken, gap, _, sourceOwn, sourceTaken, sourceGap, apart, _, small, _⟩ := source
  replace sourceOwn : Owned (reads p) (writes p) 8 (b, 32) := sourceOwn
  replace eOwn : Owned (reads p) (writes p) 1 (e, n + 1) := eOwn
  have low : Part (r 4 - 4280#64, 4280) (r 4 - 4280#64, 4288) := .head (by decide)
  obtain ⟨guard, guardFixed, keep, bytes, _⟩ := host
  obtain ⟨code, u3, u4, u15, forward, back, s15, s14, s13, s12, s5, s3, sg⟩ := frame
  have own : Owned (reads p) (writes p) 1 (d, n + 1) := place.own object
  have gapText := place.clear (taken_part stackTaken low) (gap.mono low)
  have part : Part (d, n) (d, n + 1) := .head (by omega)
  have ptr := place.ptr (gap.mono low)
  have ePtr : readLE heap b 8 = e := by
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
  have wrote := fun k out => place.write (k := k) (q := (r 4 - 4280#64, 4280)) (out := out)
  clear place
  cases c
  case' block => have code' := code .blockInvalid
  case' tx => have code' := code .txInvalid
  all_goals
    simp only [base, finish, copy, slot, size] at *
    replace object : Owned (reads p) (writes p) 8 (_, 32) := object
    x_run code'
    refine leads_branch (fun single => ?_) fun more => ?_
    · obtain rfl : n = 1 := by
        have := congrArg BitVec.toNat single
        rwa [toNat_small (by omega)] at this
      x_run code' 94 101
      refine final _ _ _ ?_ ?_ ?_ (wrote 1 _ ?_ (by decide) .refl) off
      · x_frame
      · x_fact
      · x_fact
      · region
    · have wide : n < 2 ^ 64 := by omega
      x_run code' 94 101
      x_call (leads_copy (n := n) (al := 1) (be := 1) bytes) with q out changes ⟨_, _⟩
      have next : Changes [(d, n), (r 4 - 4280#64, 4280)] heap out := by region
      first
        | have code' := code .blockInvalid
          x_run code' 94 101
        | have code' := code .txInvalid
          x_run code' 94 101
      refine final _ _ _ ?_ ?_ ?_ (wrote n _ next (by omega) .refl) off
      · x_frame
      · x_fact
      · x_fact

set_option maxRecDepth 65536 in
/-- The request for a block. -/
private theorem requesting (cover : lib.Covers (heapLibrary (native H)))
    (frame : Frame c p fs r m0 u heap) (u12 : u 12 = BitVec.ofNat 64 n) (u5 : u 5 = b)
    (u14 : u 14 = BitVec.ofNat 64 cap) (u2 : c = .block → u 2 = r 7 + 24#64)
    (u15 : c = .tx → u 15 = r 7 + 56#64) (some : 0 < n) (fit : n ≤ cap)
    (few : cap + 1 ≤ 57344) (old : Changes [(r 7 + slot c, 32), (r 4 - 4280#64, 4280)] m heap)
    (ptr : readLE heap (r 7 + slot c) 8 = r 7 + slot c + 16#64) :
    Leads p lib ⟨base c + request c, u, g, heap, fs⟩ post := by
  have store := fun d u g heap => copying (u := u) (g := g) (heap := heap) (d := d)
    host stack stackTaken source next
  obtain ⟨object, taken, gap, _, _, _, _, _, _, small, room⟩ := source
  have low : Part (r 4 - 4280#64, 4280) (r 4 - 4280#64, 4288) := .head (by decide)
  have ownAll : ∀ q ∈ [(r 7 + slot c, 32), (r 4 - 4280#64, 4280)], H.Owned m q.1 q.2 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨taken, taken_part stackTaken low⟩
  obtain ⟨guard, guardFixed, keep, bytes, _⟩ := host
  obtain ⟨code, u3, u4, x15, forward, back, s15, s14, s13, s12, s5, s3, sg⟩ := frame
  have one := units_one few
  have limit : cap + 1 ≤ largeLimit := by
    unfold largeLimit
    omega
  have pos : 0 < cap + 1 := Nat.succ_pos cap
  have placed : ∀ {q mid out fin d},
      Since H [] [(r 7 + slot c, 32), (r 4 - 4280#64, 4280)] 0 m mid →
      H.Grant [q] mid out (cap + 1) d → Part q (r 4 - 4280#64, 4280) →
      Changes [(r 7 + slot c, 32)] out fin → readLE fin (r 7 + slot c) 8 = d →
      readLE fin (r 7 + slot c + 16#64) 8 = BitVec.ofNat 64 cap →
      Storing (user p) H (r 7 + slot c) (r 4 - 4280#64, 4280) n 1 d m fin :=
    fun since grant part stores ptr size =>
      one ▸ .block since grant part taken stores fit limit ptr size
  have reached : ∀ {mid}, Changes [(r 4 - 4280#64, 4280)] heap mid →
      Changes [(r 7 + slot c, 32), (r 4 - 4280#64, 4280)] m mid := fun _ => by region
  cases c
  case' block => have code' := code .blockInvalid
  case' tx => have code' := code .txInvalid
  all_goals
    simp only [base, request, copy, slot, size] at *
    replace object : Owned (reads p) (writes p) 8 (_, 32) := object
    first
      | replace u2 := u2 trivial
        replace x15 := x15 trivial
      | replace u15 := u15 trivial
    x_run code'
    rw [show BitVec.ofNat 64 cap + 1#64 = BitVec.ofNat 64 (cap + 1) from
      (BitVec.ofNat_add ..).symm, toInt_small (by omega)]
    refine leads_branch (fun yes => absurd yes (by omega)) fun _ => ?_
    x_run code'
    refine leads_have (fun mid => Changes [(r 4 - 4280#64, 4280)] heap mid) (by region)
      fun before => ?_
    have since := Since.changes (H := H) (reached before) ownAll
    clear old reached
    have room := since.left (d := units (cap + 1)) (by rw [one]; simpa using room)
    x_heap (leads_new (n := cap + 1) cover) with q out same keeps grant
    obtain ⟨d, q0⟩ : ∃ d, q 0 = d := ⟨_, rfl⟩
    rw [q0] at grant
    have step := Since.grant grant
    first
      | have slots := step.copy
          (taken_part (since.owned stackTaken) (by region : Part (r 4 - 88#64, 96) _))
          (by simpa using by region)
      | have slots := step.copy
          (taken_part (since.owned stackTaken) (by region : Part (r 4 - 72#64, 80) _))
          (by simpa using by region)
    have still := fixed_copy (p := user p) same guardFixed
    have kept := step.copy (since.owned taken) (by simpa using by region)
    have off : Apart (r 4, 8) (d, n + 1) :=
      ((((unused_grant grant).since since).apart (taken_part stackTaken (by region))).mono
        (.head (by omega))).symm
    first
      | have code' := code .blockInvalid
        x_run code' 245
        x_run code' 245
      | have code' := code .txInvalid
        x_run code' 227
        x_run code' 227
    refine store _ _ _ _ ?_ ?_ ?_ ?_ some
      (placed since grant (by region) (by region) (by x_fact) (by x_fact)) off
    · x_frame
    all_goals x_fact

set_option maxRecDepth 65536 in
/-- The inlined code copies the string `b` over the empty string in the state. -/
theorem leads_inline (cover : lib.Covers (heapLibrary (native H)))
    (frame : Frame c p fs r m0 u m) (u2 : c = .block → u 2 = b) (u7 : c = .block → u 7 = r 7)
    (u5 : c = .tx → u 5 = b) : Leads p lib ⟨base c + start c, u, g, m, fs⟩ post := by
  have final := fun d u g heap => finishing (u := u) (g := g) (heap := heap) (d := d)
    host stackTaken source next
  have store := fun d u g heap => copying (u := u) (g := g) (heap := heap) (d := d)
    host stack stackTaken source next
  have block := fun cap u g heap => requesting (u := u) (g := g) (heap := heap) (cap := cap)
    host stack stackTaken source next cover
  obtain ⟨e, ePtr, eSize, eOwn, eTaken, eStack, eObject⟩ := source.text
  obtain ⟨object, taken, gap, empty, sourceOwn, _, sourceGap, apart, _, small, _⟩ := source
  replace sourceOwn : Owned (reads p) (writes p) 8 (b, 32) := sourceOwn
  have low : Part (r 4 - 4280#64, 4280) (r 4 - 4280#64, 4288) := .head (by decide)
  obtain ⟨code, u3, u4, u15, forward, back, s15, s14, s13, s12, s5, s3, sg⟩ := frame
  have off : n ≤ 15 → Apart (r 4, 8) (r 7 + slot c + 16#64, n + 1) := fun few =>
    (gap.mono (by region)).mono_right (part_slice (o := 16) (by omega))
  have placed := fun few : n ≤ 15 => Storing.short (H := H) (s := (r 4 - 4280#64, 4280))
    (Since.refl.less (Nat.zero_le 1)) few empty
  have same : Changes [(r 7 + slot c, 32), (r 4 - 4280#64, 4280)] m m := by region
  cases c
  case' block => have code' := code .blockInvalid
  case' tx => have code' := code .txInvalid
  all_goals
    simp only [base, start, request, copy, finish, slot, size] at *
    replace object : Owned (reads p) (writes p) 8 (_, 32) := object
    first
      | replace u2 := u2 trivial
        replace u7 := u7 trivial
        replace u15 := u15 trivial
      | replace u5 := u5 trivial
    first
      | have code' := code .blockInvalid
        x_run code'
        x_run code' 168
      | have code' := code .txInvalid
        x_run code'
        x_run code' 160
    rw [toNat_small (by omega)]
    refine leads_branch (fun long => ?_) fun short => ?_
    · x_run code'
      rw [toInt_small (by omega)]
      refine leads_branch (fun yes => absurd yes (by omega)) fun _ => ?_
      first
        | have code' : Loaded p CoreBlockAMD64.blockInvalid.image m := code'
          x_run code' 188 280
        | x_run code' 180 264
      rw [toNat_small (by omega)]
      refine leads_branch (fun few => ?_) fun many => ?_
      · x_run code' 188 180
        refine block 30 _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ (by omega) (by omega) (by decide) same empty
        · x_frame
        all_goals first | exact fun eq => InvalidCopy.noConfusion eq | (intro _; x_fact) | x_fact
      · x_run code' 188 180
        refine block n _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ (by omega) (le_refl _) small same empty
        · x_frame
        all_goals first | exact fun eq => InvalidCopy.noConfusion eq | (intro _; x_fact) | x_fact
    · x_run code' 245 227 94 101
      refine leads_branch (fun none => ?_) fun some => ?_
      · refine final _ _ _ _ ?_ ?_ ?_ (placed (by omega)) (off (by omega))
        · x_frame
        all_goals x_fact
      · refine store _ _ _ _ ?_ ?_ ?_ ?_ ?_ (placed (by omega)) (off (by omega))
        · x_frame
        · x_fact
        · x_fact
        · x_fact
        · exact Nat.pos_of_ne_zero fun zero => some (by rw [zero])

end

end BtcLean.Impl.ISA.X86.Chain.Invalid
