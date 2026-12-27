import BtcLean.Impl.ISA.RV64.Chain.RowWords
import BtcLean.Impl.ISA.RV64.Chain.StringStore
import BtcLean.Impl.ISA.RV64.Chain.TextLength

/-!
  # Building a string from a text constant in Core on RV64

  The constructor of `std::string` asks for the length of the text, requests a
  block for more than 15 bytes, and copies the text.

  Checked claims:
  * `leads_stringOf`: the object at A0 is a string with the length of the text
    at A1.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data heapLibrary)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {m mid heap : Memory}
  {r u : Nat → Word} {cell d : Word} {n : Nat} {bs : List (Word × Nat)}

/-- What the caller of the constructor provides. -/
structure TextSite (p : Permissions) (H : Heap (Data p)) (n : Nat) (r : Nat → Word) (m : Memory) :
    Prop where
  /-- The return address is even. -/
  link : (r 1).toNat % 2 = 0
  /-- The stack of the function and of the functions that it calls. -/
  stack : Owned p.readable p.writable 16 (r 2 - 4160#64, 4160)
  /-- The place for the string. -/
  object : Owned p.readable p.writable 8 (r 10, 32)
  /-- The stack is in use. -/
  stackTaken : H.Owned m (r 2 - 4160#64) 4160
  /-- So is the place for the string. -/
  taken : H.Owned m (r 10) 32
  /-- The place is not on the stack. -/
  gap : Apart (r 2 - 4160#64, 4160) (r 10, 32)
  /-- The text. -/
  text : TextAt p (r 11) n m
  /-- It is not too long. -/
  small : n + 1 ≤ largeLimit
  /-- There is room for a block. -/
  room : ∃ k, H.room m (k + units (n + 1))

/-- The memory of the function's frame. -/
structure TextSaved (p : Permissions) (lib : Library) (cell : Word) (r : Nat → Word)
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
  /-- The caller's register 20. -/
  s20 : readLE heap (r 2 - 48#64) 8 = r 20
  /-- The copy of the guard. -/
  sg : readLE heap (r 2 - 56#64) 8 = readLE heap cell 8

/-- The frame survives a call that keeps its bytes. -/
theorem TextSaved.copied (h : TextSaved p lib cell r mid) (host : Host p lib cell heap)
    (code : Linked p CoreBlockRV64.image heap)
    (frame : Copy mid heap (r 2 - 56#64) (r 2 - 56#64) 56)
    (guard : Copy mid heap cell cell 8) : TextSaved p lib cell r heap := by
  obtain ⟨_, _, s1, s8, s9, s18, s19, s20, sg⟩ := h
  constructor <;> rv_fact

/-- The registers after the prologue. -/
structure TextRegs (cell : Word) (r u : Nat → Word) : Prop where
  /-- The stack pointer. -/
  u2 : u 2 = r 2 - 64#64
  /-- The string. -/
  u9 : u 9 = r 10
  /-- The text. -/
  u19 : u 19 = r 11
  /-- The pointer to the guard. -/
  u20 : u 20 = cell
  /-- Registers that the function never touches. -/
  kept : Keeps [3, 4, 21, 22, 23, 24, 25, 26, 27] u r

/-- The place for the text is chosen, and the text may be stored. -/
structure TextStored (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell : Word) (n : Nat)
    (r : Nat → Word) (m : Memory) (u : Nat → Word) (heap : Memory) : Prop where
  /-- The frame. -/
  saved : TextSaved p lib cell r heap
  /-- The registers. -/
  regs : TextRegs cell r u
  /-- The length. -/
  u8 : u 8 = BitVec.ofNat 64 n
  /-- The place and the changes so far. -/
  place : ∃ d, u 18 = d ∧
    Storing p H (r 10) (r 2 - 4160#64, 4160) n (units (n + 1)) d m heap

set_option maxRecDepth 65536 in
/-- The length and the zero byte. -/
theorem textEnd (site : TextSite p H n r m) (now : TextStored p lib H cell n r m u heap) :
    Leads p lib ⟨coreRV64StringOfBase + 70#64, u, heap⟩
      (Handed H ⟨coreRV64StringOfBase, r, m⟩ [(r 10, 32), (r 2 - 4160#64, 4160)] fun _ heap =>
        Since H [] [(r 10, 32), (r 2 - 4160#64, 4160)] (units (n + 1)) m heap ∧
        ∃ bs, StringAt p H (r 10) n bs heap ∧ ∀ b ∈ bs, Unused H m b) := by
  obtain ⟨link, stack, object, stackTaken, taken, gap, text, small, room⟩ := site
  obtain ⟨saved, ⟨u2, u9, u19, u20, kept⟩, u8, d, u18, place⟩ := now
  have code' := saved.code .stringOf
  have host := saved.host
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes⟩ := host
  obtain ⟨_, _, s1, s8, s9, s18, s19, s20, sg⟩ := saved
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
/-- The length of the text. -/
theorem textStart (host : Host p lib cell m) (code : Linked p CoreBlockRV64.image m)
    (cover : lib.Covers (textLibrary p)) (site : TextSite p H n r m) :
    Leads p lib ⟨coreRV64StringOfBase, r, m⟩
      (Reached (coreRV64StringOfBase + 54#64) fun u heap =>
        TextSaved p lib cell r heap ∧ TextRegs cell r u ∧ u 10 = BitVec.ofNat 64 n ∧
        u 18 = r 10 + 16#64 ∧ readLE heap (r 10) 8 = r 10 + 16#64 ∧
        Changes [(r 10, 32), (r 2 - 4160#64, 4160)] m heap ∧ TextAt p (r 11) n heap) := by
  obtain ⟨link, stack, object, stackTaken, taken, gap, text, small, room⟩ := site
  have host' := host
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes⟩ := host'
  have code' := code .stringOf
  have apart : Apart (r 11, n + 1) (r 2 - 4160#64, 4160) :=
    (apart_fixed text.given.fixed stack.write .refl .refl).symm
  rv_run code' 54
  refine leads_branch (fun yes => absurd yes text.nonzero) fun _ => ?_
  rv_run code' 54
  have frame : Apart (r 10, 8) (r 2 - 56#64, 56) :=
    (gap.mono (show Part (r 2 - 56#64, 56) _ by region)).symm.mono (.head (by decide))
  refine leads_pause (known := fun mid => TextSaved p lib cell r mid ∧
    readLE mid (r 10) 8 = r 10 + 16#64 ∧ Changes [(r 10, 32), (r 2 - 4160#64, 4160)] m mid ∧
    TextAt p (r 11) n mid) ⟨?_, by rv_fact, by region, by assumption⟩ ?_
  · constructor <;> rv_fact
  rintro mid ⟨saved, ptr, old, text⟩
  have code := saved.code
  have host := saved.host
  rv_call (leads_length (n := n) cover) with q heap changes _
  have below : Changes [(r 2 - 4160#64, 4096)] mid heap := by
    rwa [show r 2 + 18446744073709551552#64 - 4096#64 = r 2 - 4160#64 by bv_omega] at changes
  refine .done ⟨rfl, ?_, ?_, by assumption, by rv_fact, by rv_fact,
    old.trans (changes_parts below ?_),
    by assumption⟩
  · exact saved.copied (by assumption) (by assumption)
      (changes_copy below (by simpa using by region))
      (changes_copy below (by simpa using by region))
  · constructor
    case kept =>
      dsimp only
      rv_keeps
    all_goals rv_fact
  · simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
      forall_eq]
    exact .inr (by region)

set_option maxRecDepth 65536 in
/-- The copy of the text by `memcpy`. -/
theorem textCopy (site : TextSite p H n r m) (text : TextAt p (r 11) n heap)
    (now : TextStored p lib H cell n r m u heap) :
    Leads p lib ⟨coreRV64StringOfBase + 132#64, u, heap⟩
      (Reached (coreRV64StringOfBase + 70#64) (TextStored p lib H cell n r m)) := by
  obtain ⟨link, stack, object, stackTaken, taken, gap, _, small, room⟩ := site
  obtain ⟨saved, ⟨u2, u9, u19, u20, kept⟩, u8, d, u18, place⟩ := now
  have code := saved.code
  have host := saved.host
  have host' := host
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes⟩ := host'
  have own := place.own object
  have gapText := place.clear stackTaken gap
  have behind := place.behind
  have code' := code .stringOf
  have part : Part (d, n) (d, n + 1) := .head (by omega)
  have dst := owned_slice own (o := 0) (k := n) (by omega)
  rw [BitVec.add_zero] at dst
  have src : Shown p.readable 1 (r 11, n) := by
    have := shown_slice text.given.shown (o := 0) (k := n) (by omega)
    rwa [BitVec.add_zero] at this
  have fixed : Apart (d, n + 1) (r 11, n + 1) :=
    apart_fixed text.given.fixed own.write .refl .refl
  have gapSource : Apart (r 2 - 4160#64, 4160) (r 11, n + 1) :=
    apart_fixed text.given.fixed stack.write .refl .refl
  have small' : n < 2 ^ 64 := by
    unfold largeLimit at small
    omega
  rv_run code'
  rv_call (leads_copy (n := n) (al := 1) (be := 1) bytes) with q out changes _
  rw [show r 2 - 64#64 - 4096#64 = r 2 - 4160#64 by rw [BitVec.sub_sub]; rfl] at changes
  have ptr := place.ptr gap
  have place := place.write changes (by omega) (.head (by decide))
  have saved : TextSaved p lib cell r out := by
    refine saved.copied (by assumption) (by assumption) (changes_copy changes ?_)
      (changes_copy changes ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨(gapText.symm.mono part).mono_right (by region), by region⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨apart_fixed guardFixed dst.write .refl .refl, by region⟩
  have code' := saved.code .stringOf
  rv_run code' 70
  refine .done ⟨rfl, saved, ?_, by rv_fact, d, by rv_fact, place⟩
  constructor
  case kept =>
    dsimp only
    rv_keeps
  all_goals rv_fact

set_option maxRecDepth 65536 in
/-- The choice of the place. -/
theorem textPlace (cover : lib.Covers (heapLibrary H)) (site : TextSite p H n r m)
    (text : TextAt p (r 11) n heap) (saved : TextSaved p lib cell r heap) (regs : TextRegs cell r u)
    (u10 : u 10 = BitVec.ofNat 64 n) (u18 : u 18 = r 10 + 16#64)
    (ptr : readLE heap (r 10) 8 = r 10 + 16#64)
    (old : Changes [(r 10, 32), (r 2 - 4160#64, 4160)] m heap) :
    Leads p lib ⟨coreRV64StringOfBase + 54#64, u, heap⟩
      (Reached (coreRV64StringOfBase + 70#64) (TextStored p lib H cell n r m)) := by
  have site' := site
  obtain ⟨link, stack, object, stackTaken, taken, gap, _, small, room⟩ := site'
  have regs' := regs
  obtain ⟨u2, u9, u19, u20, kept⟩ := regs'
  have code := saved.code
  have host := saved.host
  have host' := host
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes⟩ := host'
  have limit := small
  unfold largeLimit at limit
  have ownAll : ∀ q ∈ [(r 10, 32), (r 2 - 4160#64, 4160)], H.Owned m q.1 q.2 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨taken, stackTaken⟩
  have since : Since H [] [(r 10, 32), (r 2 - 4160#64, 4160)] 0 m heap := .changes old ownAll
  have code' := code .stringOf
  by_cases short : n ≤ 15
  · have place := Storing.short (since.less (Nat.zero_le (units (n + 1)))) short ptr
    rv_run code' 70 106 132
    rw [toNat_small (by omega)]
    refine leads_branch (fun yes => absurd yes (by omega)) fun _ => ?_
    have stored (w : Nat → Word) (now : TextRegs cell r w) (w8 : w 8 = BitVec.ofNat 64 n)
        (w18 : w 18 = r 10 + 16#64) : TextStored p lib H cell n r m w heap :=
      ⟨saved, now, w8, _, w18, place⟩
    rcases Nat.lt_trichotomy n 1 with none | rfl | more
    · obtain rfl : n = 0 := by omega
      rv_run code' 70 106 132
      rv_run code' 70 106 132
      refine .done ⟨rfl, stored _ ?_ (by rv_fact) (by rv_fact)⟩
      constructor
      case kept =>
        dsimp only
        rv_keeps
      all_goals rv_fact
    · have src : Shown p.readable 1 (r 11, 1) := by
        have := shown_slice text.given.shown (o := 0) (k := 1) (by omega)
        rwa [BitVec.add_zero] at this
      have fixed : Fixed p.writable (r 11, 1) := text.given.fixed.part (.head (by omega))
      rv_run code' 70
      rv_run code' 70
      refine leads_pause (known := fun fin => Changes [(r 10 + 16#64, 1)] heap fin)
        (by region) ?_
      intro fin stores
      have same := changes_frozen (p := p) stores (by simpa using by region)
      have frame : Apart (r 10, 32) (r 2 - 56#64, 56) :=
        gap.symm.mono_right (show Part (r 2 - 56#64, 56) _ by region)
      have saved := saved.copied (saved.host.frozen same) (saved.code.frozen same)
        (changes_copy stores (by simpa using frame.mono (by region)))
        (changes_copy stores (by simpa using by region))
      refine .done ⟨rfl, saved, ?_, by rv_fact, _, by rv_fact, place.write (k := 1)
        (q := (r 2 - 4160#64, 4160)) (stores.mono (by simp)) (by decide) .refl⟩
      constructor
      case kept =>
        dsimp only
        rv_keeps
      all_goals rv_fact
    · have ne : BitVec.ofNat 64 n ≠ 1#64 := fun eq => by
        have := congrArg BitVec.toNat eq
        rw [toNat_small (by omega)] at this
        simp at this
        omega
      rv_run code' 70 106 132
      refine leads_branch (fun yes => absurd yes ne) fun _ => ?_
      rv_run code' 70 106 132
      refine leads_branch (fun zero => absurd (ofNat_zero (by omega) zero) (by omega))
        fun _ => ?_
      change Leads p lib ⟨coreRV64StringOfBase + 132#64, _, _⟩ _
      refine textCopy site text (stored _ ?_ ?_ ?_)
      · constructor
        case kept => rv_keeps
        all_goals rv_fact
      all_goals rv_fact
  · have code' := code .stringOf
    rv_run code' 70 106 132
    rw [toNat_small (by omega)]
    refine leads_branch (fun _ => ?_) fun no => absurd (by omega) no
    rv_run code' 132
    rw [show BitVec.ofNat 64 n + 1#64 = BitVec.ofNat 64 (n + 1) from (BitVec.ofNat_add ..).symm]
    have pos : 0 < n + 1 := by omega
    have room' : ∃ k, H.room heap (k + units (n + 1)) := by
      rw [(Heap.same old ownAll).2.2]
      exact room
    rv_heap (leads_new (n := n + 1) cover) with q out same keeps _
    have grant : H.Grant [(r 2 - 64#64 - 4096#64, 4096)] heap out (n + 1) (q 10) := by
      assumption
    rw [show r 2 - 64#64 - 4096#64 = r 2 - 4160#64 by rw [BitVec.sub_sub]; rfl] at grant
    obtain ⟨d, q10⟩ : ∃ d, q 10 = d := ⟨_, rfl⟩
    rw [q10] at grant
    have part : Part (r 2 - 4160#64, 4096) (r 2 - 4160#64, 4160) := .head (by decide)
    have frame : Part (r 2 - 56#64, 56) (r 2 - 4160#64, 4160) := by region
    have saved := saved.copied (by assumption) (by assumption)
      ((Since.grant grant).copy (taken_part (since.owned stackTaken) frame)
        (by simpa using by region)) (fixed_copy same guardFixed)
    have code := saved.code
    have host := saved.host
    have code' := code .stringOf
    rv_run code' 132
    refine leads_pause (known := fun mid => Changes [(r 10, 32)] out mid ∧
      readLE mid (r 10) 8 = d ∧ readLE mid (r 10 + 16#64) 8 = BitVec.ofNat 64 n ∧
      TextAt p (r 11) n mid) ⟨by region, by rv_fact, by rv_fact, by assumption⟩ ?_
    rintro mid ⟨stores, ptr, cap, text⟩
    have same := changes_frozen (p := p) stores (by simpa using object.write)
    have saved := saved.copied (saved.host.frozen same) (saved.code.frozen same)
      (changes_copy stores (by simpa using gap.symm.mono_right frame))
      (changes_copy stores (by simpa using by region))
    have place := Storing.block (n := n) since grant part taken stores (le_refl _) small ptr cap
    change Leads p lib ⟨coreRV64StringOfBase + 132#64, _, _⟩ _
    refine textCopy site text ⟨saved, ?_, by rv_fact, d, by rv_fact, place⟩
    constructor
    case kept => rv_keeps
    all_goals rv_fact

/-- The constructor of `std::string` from a text. -/
theorem leads_stringOf (host : Host p lib cell m) (code : Linked p CoreBlockRV64.image m)
    (cover : lib.Covers (heapLibrary H)) (texts : lib.Covers (textLibrary p))
    (site : TextSite p H n r m) :
    Leads p lib ⟨coreRV64StringOfBase, r, m⟩
      (Handed H ⟨coreRV64StringOfBase, r, m⟩ [(r 10, 32), (r 2 - 4160#64, 4160)] fun _ heap =>
        Since H [] [(r 10, 32), (r 2 - 4160#64, 4160)] (units (n + 1)) m heap ∧
        ∃ bs, StringAt p H (r 10) n bs heap ∧ ∀ b ∈ bs, Unused H m b) := by
  refine (textStart host code texts site).bind ?_
  rintro ⟨_, u, heap⟩ ⟨pc, saved, regs, u10, u18, ptr, old, text⟩
  dsimp only at pc saved regs u10 u18 ptr old text
  subst pc
  refine (textPlace cover site text saved regs u10 u18 ptr old).bind ?_
  rintro ⟨_, u, heap⟩ ⟨pc, now⟩
  dsimp only at pc now
  subst pc
  exact textEnd site now

end BtcLean.Impl.ISA.RV64.Chain
