import BtcLean.Impl.ISA.RV64.Chain.RowWords
import BtcLean.Impl.ISA.RV64.Chain.StringStore

/-!
  # Assigning a string in Core on RV64

  `_M_assign` copies one string over another. In the reject paths the old
  string is always empty and has its place inside the object. A text of more
  than 15 bytes gets a block of the heap.

  Checked claims:
  * `Source.text`: the text of a string is readable and apart from the ranges
    that the function changes.
  * `leads_assign`: the object at A0 becomes a string of the same length.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data heapLibrary)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {m mid heap : Memory}
  {r u : Nat → Word} {cell a b d : Word} {n : Nat} {bs : List (Word × Nat)} {s : Word × Nat}

/-- The string at `b` is the source of an assignment to the string at `a`. The
function uses the stack `s`. -/
structure Source (p : Permissions) (H : Heap (Data p)) (a b : Word) (s : Word × Nat) (n : Nat)
    (m : Memory) : Prop where
  /-- The new string. -/
  object : Owned p.readable p.writable 8 (a, 32)
  /-- It is in use. -/
  taken : H.Owned m a 32
  /-- It is not on the stack of the function. -/
  gap : Apart s (a, 32)
  /-- It is empty and has its place inside the object. -/
  empty : readLE m a 8 = a + 16#64
  /-- The source. -/
  source : Owned p.readable p.writable 8 (b, 32)
  /-- The source is in use. -/
  sourceTaken : H.Owned m b 32
  /-- The source is not on the stack of the function. -/
  sourceGap : Apart s (b, 32)
  /-- The two objects are apart. -/
  apart : Apart (a, 32) (b, 32)
  /-- The source is a string. -/
  string : ∃ bs, StringAt p H b n bs m ∧ ∀ q ∈ bs, Apart s q ∧ Apart (a, 32) q
  /-- It is not too long. -/
  small : n + 1 ≤ 57344
  /-- There is room for a block. -/
  room : ∃ k, H.room m (k + 1)

/-- The text of the source. -/
theorem Source.text (h : Source p H a b s n m) : ∃ e, readLE m b 8 = e ∧
    readLE m (b + 8#64) 8 = BitVec.ofNat 64 n ∧ Owned p.readable p.writable 1 (e, n + 1) ∧
    H.Owned m e (n + 1) ∧ Apart s (e, n + 1) ∧ Apart (a, 32) (e, n + 1) := by
  obtain ⟨bs, ⟨size, e, ptr, place⟩, away⟩ := h.string
  refine ⟨e, ptr, size, place.own h.source, place.taken h.sourceTaken, ?_⟩
  rcases place with ⟨_, short, rfl⟩ | ⟨cap, rfl, fit, _⟩
  · have part : Part (b + 16#64, n + 1) (b, 32) := part_slice (o := 16) (by omega)
    exact ⟨h.sourceGap.mono_right part, h.apart.mono_right part⟩
  · have part : Part (e, n + 1) (e, cap + 1) := .head (by omega)
    obtain ⟨one, two⟩ := away _ (.head _)
    exact ⟨one.mono_right part, two.mono_right part⟩

/-- The two strings survive a step that leaves both objects alone. -/
theorem Source.moved {T : List (Word × Nat)} {c : Nat} (h : Source p H a b s n m)
    (step : Since H [] T c m heap) (one : ∀ q ∈ T, Apart q (a, 32))
    (two : ∀ q ∈ T, Apart q (b, 32)) (room : ∃ k, H.room heap (k + 1)) :
    Source p H a b s n heap := by
  obtain ⟨object, taken, gap, empty, source, sourceTaken, sourceGap, apart, ⟨bs, string, away⟩,
    small, _⟩ := h
  have := step.copy taken one
  exact ⟨object, step.owned taken, gap, by rv_fact, source, step.owned sourceTaken, sourceGap,
    apart, ⟨bs, string.since step sourceTaken two, away⟩, small, room⟩

/-- The function may use less of the stack. -/
theorem Source.part {t : Word × Nat} (h : Source p H a b s n m) (part : Part t s) :
    Source p H a b t n m :=
  { h with
    gap := h.gap.mono part
    sourceGap := h.sourceGap.mono part
    string := h.string.imp fun _ ⟨string, away⟩ =>
      ⟨string, fun q mem => ⟨(away q mem).1.mono part, (away q mem).2⟩⟩ }

/-- The memory of the function's frame. -/
structure AssignSaved (p : Permissions) (lib : Library) (cell : Word) (r : Nat → Word)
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
  /-- The caller's register 21. -/
  s21 : readLE heap (r 2 - 56#64) 8 = r 21
  /-- The caller's register 22. -/
  s22 : readLE heap (r 2 - 64#64) 8 = r 22
  /-- The copy of the guard. -/
  sg : readLE heap (r 2 - 72#64) 8 = readLE heap cell 8

/-- The frame survives a call that keeps its bytes. -/
theorem AssignSaved.copied (h : AssignSaved p lib cell r mid) (host : Host p lib cell heap)
    (code : Linked p CoreBlockRV64.image heap)
    (frame : Copy mid heap (r 2 - 72#64) (r 2 - 72#64) 72)
    (guard : Copy mid heap cell cell 8) : AssignSaved p lib cell r heap := by
  obtain ⟨_, _, s1, s8, s9, s18, s19, s20, s21, s22, sg⟩ := h
  constructor <;> rv_fact

/-- The registers after the prologue. -/
structure AssignRegs (cell : Word) (n : Nat) (r u : Nat → Word) : Prop where
  /-- The stack pointer. -/
  u2 : u 2 = r 2 - 80#64
  /-- The new string. -/
  u8 : u 8 = r 10
  /-- The source. -/
  u9 : u 9 = r 11
  /-- The length. -/
  u19 : u 19 = BitVec.ofNat 64 n
  /-- The pointer to the guard. -/
  u20 : u 20 = cell
  /-- Registers that the function never touches. -/
  kept : Keeps [3, 4, 23, 24, 25, 26, 27] u r

/-- The place for the text is chosen, and the text may be stored. -/
structure AssignStored (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell : Word) (n : Nat)
    (r : Nat → Word) (m : Memory) (u : Nat → Word) (heap : Memory) : Prop where
  /-- The frame. -/
  saved : AssignSaved p lib cell r heap
  /-- The registers. -/
  regs : AssignRegs cell n r u
  /-- The place and the changes so far. -/
  place : ∃ d, u 18 = d ∧ Storing p H (r 10) (r 2 - 4176#64, 4176) n 1 d m heap

/-- What the caller of the assignment provides. -/
structure AssignSite (p : Permissions) (H : Heap (Data p)) (n : Nat) (r : Nat → Word)
    (m : Memory) : Prop where
  /-- The return address is even. -/
  link : (r 1).toNat % 2 = 0
  /-- The stack of the function and of the functions that it calls. -/
  stack : Owned p.readable p.writable 16 (r 2 - 4176#64, 4176)
  /-- The stack is in use. -/
  stackTaken : H.Owned m (r 2 - 4176#64) 4176
  /-- The two strings. -/
  source : Source p H (r 10) (r 11) (r 2 - 4176#64, 4176) n m

set_option maxRecDepth 65536 in
/-- The length and the zero byte. -/
theorem assignEnd (site : AssignSite p H n r m)
    (now : AssignStored p lib H cell n r m u heap) :
    Leads p lib ⟨coreRV64StringAssignBase + 68#64, u, heap⟩
      (Handed H ⟨coreRV64StringAssignBase, r, m⟩ [(r 10, 32), (r 2 - 4176#64, 4176)] fun _ heap =>
        Since H [] [(r 10, 32), (r 2 - 4176#64, 4176)] 1 m heap ∧
        ∃ bs, StringAt p H (r 10) n bs heap ∧ ∀ b ∈ bs, Unused H m b) := by
  obtain ⟨link, stack, stackTaken, source⟩ := site
  obtain ⟨object, taken, gap, empty, _, _, _, _, _, small, _⟩ := source
  obtain ⟨saved, ⟨u2, u8, u9, u19, u20, kept⟩, d, u18, place⟩ := now
  have code' := saved.code .stringAssign
  have host := saved.host
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes⟩ := host
  obtain ⟨_, _, s1, s8, s9, s18, s19, s20, s21, s22, sg⟩ := saved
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
/-- The copy of the text. -/
theorem assignCopy (site : AssignSite p H n r m) (pos : 0 < n)
    (now : AssignStored p lib H cell n r m u heap) :
    Leads p lib ⟨coreRV64StringAssignBase + 168#64, u, heap⟩
      (Reached (coreRV64StringAssignBase + 68#64) (AssignStored p lib H cell n r m)) := by
  obtain ⟨link, stack, stackTaken, source⟩ := site
  obtain ⟨e, ePtr, eSize, eOwn, eTaken, eStack, eObject⟩ := source.text
  obtain ⟨object, taken, gap, empty, sourceOwn, sourceTaken, sourceGap, apart, _, small, _⟩ :=
    source
  obtain ⟨saved, ⟨u2, u8, u9, u19, u20, kept⟩, d, u18, place⟩ := now
  have code := saved.code
  have host := saved.host
  have host' := host
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes⟩ := host'
  have own := place.own object
  have gapText := place.clear stackTaken gap
  have code' := code .stringAssign
  have part : Part (d, n) (d, n + 1) := .head (by omega)
  have ptr := place.ptr gap
  have ePtr' : readLE heap (r 11) 8 = e := by
    have := place.copy sourceTaken apart sourceGap
    rv_fact
  have eApart := (place.clear eTaken eObject.symm).symm
  have dst := owned_slice own (o := 0) (k := n) (by omega)
  have src := shown_slice eOwn.toShown (o := 0) (k := n) (by omega)
  rw [BitVec.add_zero] at dst src
  have behind := (place.behind.mono part).mono_right (.head (by decide : 8 ≤ 16))
  have saves (out : Memory) (new : Changes [(d, n), (r 2 - 4176#64, 4096)] heap out) :
      AssignSaved p lib cell r out := by
    have same := changes_frozen (p := p) new (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨dst.write, by region⟩)
    refine saved.copied (host.frozen same) (code.frozen same) (changes_copy new ?_)
      (changes_copy new ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨(gapText.symm.mono part).mono_right (by region), by region⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨apart_fixed guardFixed own.write part .refl, by region⟩
  rv_run code'
  refine leads_branch (fun yes => ?_) fun _ => ?_
  · obtain rfl : n = 1 := by
      have := congrArg BitVec.toNat yes
      rw [toNat_small (by omega)] at this
      exact this
    rv_run code' 68
    refine leads_pause (known := fun out => Changes [(d, 1), (r 2 - 4176#64, 4096)] heap out)
      (by region) ?_
    intro out stores
    refine .done ⟨rfl, saves out stores, ?_, d, by rv_fact,
      place.write stores (by decide) (.head (by decide))⟩
    constructor
    case kept =>
      dsimp only
      rv_keeps
    all_goals rv_fact
  · have wide : n < 2 ^ 64 := by omega
    have cut : Part (e, n) (e, n + 1) := .head (by omega)
    rv_run code' 68
    rv_call (leads_copy (n := n) (al := 1) (be := 1) bytes) with q out changes _
    rw [show r 2 - 80#64 - 4096#64 = r 2 - 4176#64 by rw [BitVec.sub_sub]; rfl] at changes
    have saved := saves out changes
    have ptr' := (place.write changes (by omega) (.head (by decide))).ptr gap
    have place := place.write changes (by omega) (.head (by decide))
    have code' := saved.code .stringAssign
    rv_run code' 68
    refine .done ⟨rfl, saved, ?_, d, by rv_fact, place⟩
    constructor
    case kept =>
      dsimp only
      rv_keeps
    all_goals rv_fact

set_option maxRecDepth 65536 in
/-- The request for a block. -/
theorem assignBlock {cap : Nat} (cover : lib.Covers (heapLibrary H)) (site : AssignSite p H n r m)
    (saved : AssignSaved p lib cell r mid) (regs : AssignRegs cell n r u)
    (u21 : u 21 = BitVec.ofNat 64 cap) (u22 : u 22 = r 10 + 16#64)
    (fit : n ≤ cap) (small : cap + 1 ≤ 57344)
    (old : Changes [(r 2 - 4176#64, 4176)] m mid) :
    Leads p lib ⟨coreRV64StringAssignBase + 124#64, u, mid⟩
      (Reached (coreRV64StringAssignBase + 168#64) (AssignStored p lib H cell n r m)) := by
  obtain ⟨link, stack, stackTaken, source⟩ := site
  obtain ⟨object, taken, gap, empty, _, _, _, _, _, _, room⟩ := source
  obtain ⟨u2, u8, u9, u19, u20, kept⟩ := regs
  have since : Since H [] [(r 10, 32), (r 2 - 4176#64, 4176)] 0 m mid :=
    (Since.changes old (by simpa using stackTaken)).parts (by simp [Part.refl])
  have code := saved.code
  have host := saved.host
  have host' := host
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes⟩ := host'
  have code' := code .stringAssign
  have one := units_one small
  have limit : cap + 1 ≤ largeLimit := by
    unfold largeLimit
    omega
  have pos : 0 < cap + 1 := by omega
  rv_run code' 168
  rw [show BitVec.ofNat 64 cap + 1#64 = BitVec.ofNat 64 (cap + 1) from (BitVec.ofNat_add ..).symm,
    toInt_small (by omega)]
  refine leads_branch (fun yes => absurd yes (by omega)) fun _ => ?_
  rv_run code' 168
  have room' : ∃ k, H.room mid (k + units (cap + 1)) := by
    rw [(Heap.same old (by simpa using stackTaken)).2.2, one]
    exact room
  have part : Part (r 2 - 4176#64, 4096) (r 2 - 4176#64, 4176) := .head (by decide)
  have frame : Part (r 2 - 72#64, 72) (r 2 - 4176#64, 4176) := by region
  have old' : Copy m mid (r 10) (r 10) 32 := changes_copy old (by simpa using gap)
  rv_heap (leads_new (n := cap + 1) cover) with q out same keeps _
  have grant : H.Grant [(r 2 - 80#64 - 4096#64, 4096)] mid out (cap + 1) (q 10) := by
    assumption
  rw [show r 2 - 80#64 - 4096#64 = r 2 - 4176#64 by rw [BitVec.sub_sub]; rfl] at grant
  obtain ⟨d, q10⟩ : ∃ d, q 10 = d := ⟨_, rfl⟩
  rw [q10] at grant
  have step := Since.grant grant
  have saved := saved.copied (by assumption) (by assumption)
    (step.copy (taken_part (since.owned stackTaken) frame) (by simpa using by region))
    (fixed_copy same guardFixed)
  have still : readLE out (r 10) 8 = r 10 + 16#64 := by
    have := step.copy (since.owned taken) (by simpa using gap.mono part)
    rv_fact
  have code := saved.code
  have host := saved.host
  have code' := code .stringAssign
  rv_run code' 168
  rv_run code' 168
  refine leads_pause (known := fun fin => Changes [(r 10, 32)] out fin ∧
    readLE fin (r 10) 8 = d ∧ readLE fin (r 10 + 16#64) 8 = BitVec.ofNat 64 cap)
    ⟨by region, by rv_fact, by rv_fact⟩ ?_
  rintro fin ⟨stores, ptr, full⟩
  have same := changes_frozen (p := p) stores (by simpa using object.write)
  have saved := saved.copied (saved.host.frozen same) (saved.code.frozen same)
    (changes_copy stores (by simpa using gap.symm.mono_right frame))
    (changes_copy stores (by simpa using by region))
  have place := Storing.block (n := n) since grant part taken stores fit limit ptr full
  rw [one] at place
  refine .done ⟨rfl, saved, ?_, d, by rv_fact, place⟩
  constructor
  case kept =>
    dsimp only
    rv_keeps
  all_goals rv_fact

set_option maxRecDepth 65536 in
/-- The choice of the place. -/
theorem assignStart (host : Host p lib cell m) (code : Linked p CoreBlockRV64.image m)
    (cover : lib.Covers (heapLibrary H)) (site : AssignSite p H n r m) :
    Leads p lib ⟨coreRV64StringAssignBase, r, m⟩
      (Reached (if n = 0 then coreRV64StringAssignBase + 68#64
        else coreRV64StringAssignBase + 168#64) (AssignStored p lib H cell n r m)) := by
  have site' := site
  obtain ⟨link, stack, stackTaken, source⟩ := site'
  obtain ⟨e, ePtr, eSize, eOwn, eTaken, eStack, eObject⟩ := source.text
  obtain ⟨object, taken, gap, empty, sourceOwn, sourceTaken, sourceGap, apart, _, small, room⟩ :=
    source
  have host' := host
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes⟩ := host'
  have ne : r 10 ≠ r 11 := fun eq => apart (r 10) (by
    rw [Hits, BitVec.sub_self]
    change 0 < 32
    decide) (by
    rw [Hits, eq, BitVec.sub_self]
    change 0 < 32
    decide)
  have code' := code .stringAssign
  rv_run code' 68 168
  refine leads_branch (fun yes => absurd yes ne) fun _ => ?_
  rv_run code' 68 168
  rv_run code' 68 168
  rw [toNat_small (by omega)]
  have stackEmpty := gap.symm.mono (.head (by decide) : Part (r 10, 8) (r 10, 32))
  refine leads_pause (known := fun mid => AssignSaved p lib cell r mid ∧
    readLE mid (r 10) 8 = r 10 + 16#64 ∧ Changes [(r 2 - 4176#64, 4176)] m mid)
    ⟨?_, by rv_fact, by region⟩ ?_
  · constructor <;> rv_fact
  rintro mid ⟨saved, ptr, old⟩
  have since : Since H [] [(r 10, 32), (r 2 - 4176#64, 4176)] 0 m mid :=
    (Since.changes old (by simpa using stackTaken)).parts (by simp [Part.refl])
  have code := saved.code
  have host := saved.host
  have code' := code .stringAssign
  refine leads_branch (fun short => ?_) fun long => ?_
  · have place := Storing.short (since.less (Nat.zero_le 1)) short ptr
    rv_run code' 68 168
    refine leads_branch (fun none => ?_) fun some => ?_
    · rw [ite_eq_left (ofNat_zero (by omega) none)]
      refine .done ⟨rfl, saved, ?_, _, by rv_fact, place⟩
      constructor
      case kept =>
        dsimp only
        rv_keeps
      all_goals rv_fact
    · rw [ite_eq_right fun zero => some (by rw [zero])]
      refine .done ⟨rfl, saved, ?_, _, by rv_fact, place⟩
      constructor
      case kept =>
        dsimp only
        rv_keeps
      all_goals rv_fact
  · rw [ite_eq_right (by omega)]
    rv_run code' 68 168
    rw [toInt_small (by omega)]
    refine leads_branch (fun yes => absurd yes (by omega)) fun _ => ?_
    rv_run code' 68 168 124
    rw [toNat_small (by omega)]
    refine leads_branch (fun few => ?_) fun many => ?_
    · rv_run code' 68 168 124
      change Leads p lib ⟨coreRV64StringAssignBase + 124#64, _, _⟩ _
      refine assignBlock (cap := 30) cover site saved ?_ (by rv_fact) (by rv_fact) (by omega)
        (by decide) old
      constructor
      case kept => rv_keeps
      all_goals rv_fact
    · rv_run code' 68 168 124
      change Leads p lib ⟨coreRV64StringAssignBase + 124#64, _, _⟩ _
      refine assignBlock (cap := n) cover site saved ?_ (by rv_fact) (by rv_fact) (le_refl _)
        small old
      constructor
      case kept => rv_keeps
      all_goals rv_fact

/-- The assignment. -/
theorem leads_assign (host : Host p lib cell m) (code : Linked p CoreBlockRV64.image m)
    (cover : lib.Covers (heapLibrary H)) (site : AssignSite p H n r m) :
    Leads p lib ⟨coreRV64StringAssignBase, r, m⟩
      (Handed H ⟨coreRV64StringAssignBase, r, m⟩ [(r 10, 32), (r 2 - 4176#64, 4176)] fun _ heap =>
        Since H [] [(r 10, 32), (r 2 - 4176#64, 4176)] 1 m heap ∧
        ∃ bs, StringAt p H (r 10) n bs heap ∧ ∀ b ∈ bs, Unused H m b) := by
  refine (assignStart host code cover site).bind ?_
  rintro ⟨_, u, heap⟩ ⟨pc, now⟩
  dsimp only at pc now
  subst pc
  rcases Nat.eq_zero_or_pos n with none | pos
  · rw [ite_eq_left none]
    exact assignEnd site now
  · rw [ite_eq_right (by omega)]
    refine (assignCopy site pos now).bind ?_
    rintro ⟨_, u, heap⟩ ⟨pc, now⟩
    dsimp only at pc now
    subst pc
    exact assignEnd site now

end BtcLean.Impl.ISA.RV64.Chain
