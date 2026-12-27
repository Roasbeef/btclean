import BtcLean.Impl.ISA.RV64.Chain.StringAssign

/-!
  # Copying a string in Core on RV64

  The copy constructor of `std::string` requests a block for more than 15 bytes and copies
  the text.

  Checked claims:
  * `leads_stringCopy`: the object at A0 is a string with the length of the string at A1.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data heapLibrary)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {m mid heap : Memory}
  {r u : Nat → Word} {cell d e : Word} {n : Nat}

/-- What the caller of the constructor provides. -/
structure CopySite (p : Permissions) (H : Heap (Data p)) (n : Nat) (r : Nat → Word) (m : Memory) :
    Prop where
  /-- The return address is even. -/
  link : (r 1).toNat % 2 = 0
  /-- The stack of the function and of the functions that it calls. -/
  stack : Owned p.readable p.writable 16 (r 2 - 4160#64, 4160)
  /-- The stack is in use. -/
  stackTaken : H.Owned m (r 2 - 4160#64) 4160
  /-- The place for the string. -/
  object : Owned p.readable p.writable 8 (r 10, 32)
  /-- It is in use. -/
  taken : H.Owned m (r 10) 32
  /-- The place is not on the stack. -/
  gap : Apart (r 2 - 4160#64, 4160) (r 10, 32)
  /-- The source. -/
  source : Owned p.readable p.writable 8 (r 11, 32)
  /-- It is in use. -/
  sourceTaken : H.Owned m (r 11) 32
  /-- The source is not on the stack. -/
  sourceGap : Apart (r 2 - 4160#64, 4160) (r 11, 32)
  /-- The two objects are apart. -/
  apart : Apart (r 10, 32) (r 11, 32)
  /-- The source is a string. -/
  string : ∃ bs, StringAt p H (r 11) n bs m ∧
    ∀ q ∈ bs, Apart (r 2 - 4160#64, 4160) q ∧ Apart (r 10, 32) q
  /-- It is not too long. -/
  small : n + 1 ≤ 57344
  /-- There is room for a block. -/
  room : ∃ k, H.room m (k + 1)

/-- The text of the source. -/
theorem CopySite.text (h : CopySite p H n r m) : ∃ e, readLE m (r 11) 8 = e ∧
    readLE m (r 11 + 8#64) 8 = BitVec.ofNat 64 n ∧ Owned p.readable p.writable 1 (e, n + 1) ∧
    H.Owned m e (n + 1) ∧ Apart (r 2 - 4160#64, 4160) (e, n + 1) ∧
    Apart (r 10, 32) (e, n + 1) := by
  obtain ⟨bs, ⟨size, e, ptr, place⟩, away⟩ := h.string
  refine ⟨e, ptr, size, place.own h.source, place.taken h.sourceTaken, ?_⟩
  rcases place with ⟨_, short, rfl⟩ | ⟨cap, rfl, fit, _⟩
  · have part : Part (r 11 + 16#64, n + 1) (r 11, 32) := part_slice (o := 16) (by omega)
    exact ⟨h.sourceGap.mono_right part, h.apart.mono_right part⟩
  · have part : Part (e, n + 1) (e, cap + 1) := .head (by omega)
    obtain ⟨one, two⟩ := away _ (.head _)
    exact ⟨one.mono_right part, two.mono_right part⟩

/-- The memory of the function's frame. -/
structure CopySaved (p : Permissions) (lib : Library) (cell : Word) (r : Nat → Word)
    (heap : Memory) : Prop where
  /-- The guard and the library. -/
  host : Host p lib cell heap
  /-- The code. -/
  code : Linked p CoreBlockRV64.image heap
  /-- The return address. -/
  s1 : readLE heap (r 2 - 8#64) 8 = r 1
  /-- The caller's register 8. -/
  s8 : readLE heap (r 2 - 16#64) 8 = r 8
  /-- The caller's register 9. -/
  s9 : readLE heap (r 2 - 24#64) 8 = r 9
  /-- The caller's register 18. -/
  s18 : readLE heap (r 2 - 32#64) 8 = r 18
  /-- The caller's register 19. -/
  s19 : readLE heap (r 2 - 40#64) 8 = r 19
  /-- The copy of the guard. -/
  sg : readLE heap (r 2 - 56#64) 8 = readLE heap cell 8

/-- The frame survives a call that keeps its bytes. -/
theorem CopySaved.copied (h : CopySaved p lib cell r mid) (host : Host p lib cell heap)
    (code : Linked p CoreBlockRV64.image heap)
    (frame : Copy mid heap (r 2 - 56#64) (r 2 - 56#64) 56)
    (guard : Copy mid heap cell cell 8) : CopySaved p lib cell r heap := by
  obtain ⟨_, _, s1, s8, s9, s18, s19, sg⟩ := h
  constructor <;> rv_fact

/-- The registers after the prologue. -/
structure CopyRegs (cell : Word) (n : Nat) (r u : Nat → Word) : Prop where
  /-- The stack pointer. -/
  u2 : u 2 = r 2 - 64#64
  /-- The new string. -/
  u8 : u 8 = r 10
  /-- The length. -/
  u9 : u 9 = BitVec.ofNat 64 n
  /-- The pointer to the guard. -/
  u18 : u 18 = cell
  /-- Registers that the function never touches. -/
  kept : Keeps [3, 4, 20, 21, 22, 23, 24, 25, 26, 27] u r

/-- The effect of the copy. -/
abbrev StringCopied (p : Permissions) (H : Heap (Data p)) (n : Nat) (r : Nat → Word) (m : Memory) :
    State → Prop :=
  Handed H ⟨coreRV64StringCopyBase, r, m⟩ [(r 10, 32), (r 2 - 4160#64, 4160)] fun _ heap =>
    Since H [] [(r 10, 32), (r 2 - 4160#64, 4160)] 1 m heap ∧
    ∃ bs, StringAt p H (r 10) n bs heap ∧ ∀ b ∈ bs, Unused H m b

set_option maxRecDepth 65536 in
/-- The length and the zero byte. -/
theorem copyEnd (site : CopySite p H n r m) (saved : CopySaved p lib cell r heap)
    (regs : CopyRegs cell n r u) (u10 : u 10 = d)
    (place : Storing p H (r 10) (r 2 - 4160#64, 4160) n 1 d m heap) :
    Leads p lib ⟨coreRV64StringCopyBase + 60#64, u, heap⟩ (StringCopied p H n r m) := by
  obtain ⟨link, stack, stackTaken, object, taken, gap, _, _, _, _, _, small, _⟩ := site
  obtain ⟨u2, u8, u9, u18, kept⟩ := regs
  have code' := saved.code .stringCopy
  have host := saved.host
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes⟩ := host
  obtain ⟨_, _, s1, s8, s9, s18, s19, sg⟩ := saved
  have own := place.own object
  have gapText := place.clear stackTaken gap
  have behind := place.behind
  have byte := owned_slice own (o := n) (k := 1) (by omega)
  have part : Part (d + BitVec.ofNat 64 n, 1) (d, n + 1) := part_slice (by omega)
  have gapByte := gapText.mono_right part
  have guardByte : Apart (d + BitVec.ofNat 64 n, 1) (cell, 8) :=
    apart_fixed guardFixed byte.write .refl .refl
  have behindByte : Apart (d + BitVec.ofNat 64 n, 1) (r 10 + 8#64, 8) :=
    (behind.mono part).mono_right (by region)
  rv_run code'
  rv_run code'
  refine leads_pause (known := fun fin => Changes [(r 10 + 8#64, 8),
    (d + BitVec.ofNat 64 n, 1)] heap fin ∧ readLE fin (r 10 + 8#64) 8 = BitVec.ofNat 64 n)
    ⟨by region, by rv_fact⟩ ?_
  rintro fin ⟨stores, size⟩
  obtain ⟨since, string⟩ := place.finish taken stackTaken gap stores size
  exact handed_back link rfl (by rv_fact) (by rv_keeps) since.keeps ⟨since, string⟩

set_option maxRecDepth 65536 in
/-- The copy of the text by `memcpy`. The two copies of the call are at the offsets 96 and
132. -/
theorem copyMove {o : Word} (at_ : o = 96#64 ∨ o = 132#64) (site : CopySite p H n r m)
    (saved : CopySaved p lib cell r heap) (regs : CopyRegs cell n r u) (u10 : u 10 = d)
    (u19 : u 19 = e) (place : Storing p H (r 10) (r 2 - 4160#64, 4160) n 1 d m heap)
    (own : Owned p.readable p.writable 1 (e, n + 1)) (used : H.Owned m e (n + 1))
    (sourceGap : Apart (r 2 - 4160#64, 4160) (e, n + 1)) (apart : Apart (r 10, 32) (e, n + 1)) :
    Leads p lib ⟨coreRV64StringCopyBase + o, u, heap⟩ (StringCopied p H n r m) := by
  have site' := site
  obtain ⟨link, stack, stackTaken, object, taken, gap, _, _, _, _, _, small, _⟩ := site'
  obtain ⟨u2, u8, u9, u18, kept⟩ := regs
  have code := saved.code
  have host := saved.host
  have host' := host
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes⟩ := host'
  have code' := code .stringCopy
  have mine := place.own object
  have gapText := place.clear stackTaken gap
  have ptr := place.ptr gap
  have behind := place.behind
  have part : Part (d, n) (d, n + 1) := .head (by omega)
  have dst := owned_slice mine (o := 0) (k := n) (by omega)
  have src := owned_slice own (o := 0) (k := n) (by omega)
  rw [BitVec.add_zero] at dst src
  have away : Apart (d, n) (e, n) := by
    refine (place.clear used apart.symm).symm.mono part |>.mono_right (.head (by omega))
  have wide : n < 2 ^ 64 := by omega
  have gapSource := sourceGap.mono_right (.head (by omega) : Part (e, n) (e, n + 1))
  rcases at_ with rfl | rfl
  all_goals
    rv_run code'
    rv_call (leads_copy (n := n) (al := 1) (be := 1) bytes) with q out changes _
    rw [show r 2 - 64#64 - 4096#64 = r 2 - 4160#64 by rw [BitVec.sub_sub]; rfl] at changes
    have place := place.write changes (by omega) (.head (by decide))
    have saved : CopySaved p lib cell r out := by
      refine saved.copied (by assumption) (by assumption) (changes_copy changes ?_)
        (changes_copy changes ?_)
      · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨(gapText.symm.mono part).mono_right (by region), by region⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨apart_fixed guardFixed dst.write .refl .refl, by region⟩
    have ptr := place.ptr gap
    have code' := saved.code .stringCopy
    rv_run code' 60
    refine copyEnd site saved ?_ ?_ place
    · constructor
      case kept => rv_keeps
      all_goals rv_fact
    · rv_fact

set_option maxRecDepth 65536 in
/-- The copy constructor of `std::string`. -/
theorem leads_stringCopy (host : Host p lib cell m) (code : Linked p CoreBlockRV64.image m)
    (cover : lib.Covers (heapLibrary H)) (site : CopySite p H n r m) :
    Leads p lib ⟨coreRV64StringCopyBase, r, m⟩ (StringCopied p H n r m) := by
  obtain ⟨e, ptr, size, own, used, sourceGap, apart⟩ := site.text
  have site' := site
  obtain ⟨link, stack, stackTaken, object, taken, gap, source, sourceTaken, gapObject, two, _,
    small, room⟩ := site'
  have host' := host
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes⟩ := host'
  have code' := code .stringCopy
  have later : Later p m m := .refl
  rv_run code' 60 94
  rw [toNat_small (by omega)]
  refine leads_pause (known := fun mid => CopySaved p lib cell r mid ∧
    Changes [(r 10, 8), (r 2 - 4160#64, 4160)] m mid ∧ Later p m mid ∧
    readLE mid (r 10) 8 = r 10 + 16#64)
    ⟨?_, by region, by assumption, by rv_fact⟩ ?_
  · constructor <;> rv_fact
  rintro mid ⟨saved, stores, later, ptr'⟩
  have first : Changes [(r 10, 32), (r 2 - 4160#64, 4160)] m mid :=
    changes_parts stores (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
        forall_eq_or_imp, forall_eq]
      exact ⟨.inl (by region), .inr .refl⟩)
  have ownAll : ∀ q ∈ [(r 10, 32), (r 2 - 4160#64, 4160)], H.Owned m q.1 q.2 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨taken, stackTaken⟩
  have since : Since H [] [(r 10, 32), (r 2 - 4160#64, 4160)] 0 m mid := .changes first ownAll
  have code := saved.code
  have code' := code .stringCopy
  have host := saved.host
  have limit : n + 1 ≤ largeLimit := by
    unfold largeLimit
    omega
  refine leads_branch (fun long => ?_) fun short => ?_
  · rv_run code' 120
    refine leads_branch (fun yes => ?_) fun _ => ?_
    · rw [toInt_small (by omega)] at yes
      omega
    rv_run code' 120
    rw [show BitVec.ofNat 64 n + 1#64 = BitVec.ofNat 64 (n + 1) from (BitVec.ofNat_add ..).symm]
    refine leads_branch (fun yes => ?_) fun _ => ?_
    · rw [toInt_small (by omega)] at yes
      omega
    rv_run code' 120
    have pos : 0 < n + 1 := by omega
    have room' : ∃ k, H.room mid (k + units (n + 1)) := by
      rw [(Heap.same first ownAll).2.2, units_one (by omega)]
      exact room
    rv_heap (leads_new (n := n + 1) cover) with q out same keeps _
    have grant : H.Grant [(r 2 - 4160#64, 4096)] mid out (n + 1) (q 10) := by
      rw [show r 2 - 4160#64 = r 2 + 18446744073709551552#64 - 4096#64 by bv_omega]
      assumption
    obtain ⟨d, q10⟩ : ∃ d, q 10 = d := ⟨_, rfl⟩
    rw [q10] at grant
    have part : Part (r 2 - 4160#64, 4096) (r 2 - 4160#64, 4160) := .head (by decide)
    have frame : Part (r 2 - 56#64, 56) (r 2 - 4160#64, 4160) := by region
    have saved := saved.copied (by assumption) (by assumption)
      ((Since.grant grant).copy (taken_part (since.owned stackTaken) frame)
        (by simpa using by region)) (fixed_copy same guardFixed)
    have code := saved.code
    have host := saved.host
    have code' := code .stringCopy
    rv_run code' 132
    refine leads_pause (known := fun mid => Changes [(r 10, 32)] out mid ∧
      readLE mid (r 10) 8 = d ∧ readLE mid (r 10 + 16#64) 8 = BitVec.ofNat 64 n)
      ⟨by region, by rv_fact, by rv_fact⟩ ?_
    rintro mid ⟨stores, ptr, cap⟩
    have same := changes_frozen (p := p) stores (by simpa using object.write)
    have saved := saved.copied (saved.host.frozen same) (saved.code.frozen same)
      (changes_copy stores (by simpa using gap.symm.mono_right frame))
      (changes_copy stores (by simpa using by region))
    have place := Storing.block (n := n) since grant part taken stores (le_refl _) limit ptr cap
    rw [units_one (by omega)] at place
    refine copyMove (.inr rfl) site saved ?_ (by rv_fact) (by rv_fact) place own used sourceGap apart
    constructor
    case kept => rv_keeps
    all_goals rv_fact
  · have place := Storing.short (since.less (Nat.zero_le 1)) (by omega : n ≤ 15) ptr'
    rcases Nat.lt_trichotomy n 1 with none | rfl | more
    · obtain rfl : n = 0 := by omega
      rv_run code' 60 94
      rv_run code' 60 96
      refine copyEnd site saved ?_ (by rv_fact) place
      constructor
      case kept => rv_keeps
      all_goals rv_fact
    · have src := owned_slice own (o := 0) (k := 1) (by omega)
      rw [BitVec.add_zero] at src
      rv_run code' 60 94
      rv_run code' 60
      refine leads_pause (known := fun fin => Changes [(r 10 + 16#64, 1)] mid fin)
        (by region) ?_
      intro fin stores
      have same := changes_frozen (p := p) stores (by simpa using by region)
      have frame : Apart (r 10, 32) (r 2 - 56#64, 56) :=
        gap.symm.mono_right (show Part (r 2 - 56#64, 56) _ by region)
      have saved := saved.copied (saved.host.frozen same) (saved.code.frozen same)
        (changes_copy stores (by simpa using frame.mono (by region)))
        (changes_copy stores (by simpa using by region))
      refine copyEnd site saved ?_ (by rv_fact) (place.write (k := 1)
        (q := (r 2 - 4160#64, 4160)) (stores.mono (by simp)) (by decide) .refl)
      constructor
      case kept => rv_keeps
      all_goals rv_fact
    · have ne : BitVec.ofNat 64 n ≠ 1#64 := fun eq => by
        have := congrArg BitVec.toNat eq
        rw [toNat_small (by omega)] at this
        simp at this
        omega
      rv_run code' 60 94
      refine leads_branch (fun yes => absurd yes ne) fun _ => ?_
      rv_run code' 60 96
      refine leads_branch (fun zero => absurd (ofNat_zero (by omega) zero) (by omega))
        fun _ => ?_
      refine copyMove (.inl rfl) site saved ?_ (by rv_fact) (by rv_fact) place own used sourceGap
        apart
      constructor
      case kept => rv_keeps
      all_goals rv_fact

end BtcLean.Impl.ISA.RV64.Chain
