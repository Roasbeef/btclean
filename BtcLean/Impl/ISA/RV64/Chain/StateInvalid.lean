import BtcLean.Impl.ISA.RV64.Chain.StringAssign

/-!
  # Recording a rejection in Core on RV64

  `ValidationState::Invalid` stores the result code, copies the two texts into
  the state and sets the mode of the state to invalid. It returns false. The
  binary has one copy of the function for blocks and one for transactions.

  Checked claims:
  * `leads_invalid`: both copies turn a fresh state into a state with the mode
    `1` and the given result code.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data heapLibrary)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {m mid heap : Memory}
  {r u : Nat → Word} {cell a b d : Word} {n k : Nat} {bs : List (Word × Nat)} {s : Word × Nat}

/-- The two copies of the function. -/
inductive InvalidCopy where
  /-- The copy for blocks. -/
  | block
  /-- The copy for transactions. -/
  | tx

/-- The linked address of a copy. -/
def InvalidCopy.base : InvalidCopy → Word
  | .block => coreRV64BlockInvalidBase
  | .tx => coreRV64TxInvalidBase

/-- The state object at `a` has no verdict yet and two empty texts. -/
structure FreshState (p : Permissions) (H : Heap (Data p)) (a : Word) (m : Memory) : Prop where
  /-- The program may use the object. -/
  object : Owned p.readable p.writable 8 (a, 72)
  /-- It is in use. -/
  taken : H.Owned m a 72
  /-- The mode is valid. -/
  mode : readLE m a 4 = 0#64
  /-- The reason is empty. -/
  reason : readLE m (a + 8#64) 8 = a + 24#64
  /-- The message is empty. -/
  message : readLE m (a + 40#64) 8 = a + 56#64

/-- The state object at `a` has the mode invalid and the result code `code`. -/
structure RejectedState (p : Permissions) (H : Heap (Data p)) (a code : Word) (m0 m : Memory) :
    Prop where
  /-- The mode is invalid. -/
  mode : readLE m a 4 = 1#64
  /-- The result code. -/
  result : readLE m (a + 4#64) 4 = code
  /-- The reason and the message are strings. Their blocks were not in use in
  the memory `m0`. -/
  texts : ∃ n k bs cs, StringAt p H (a + 8#64) n bs m ∧ StringAt p H (a + 40#64) k cs m ∧
    (∀ q ∈ bs, Unused H m0 q) ∧ (∀ q ∈ cs, Unused H m0 q) ∧ ∀ q ∈ cs, ∀ r ∈ bs, Apart q r

/-- The reason and the message in the state at `a` are short enough for one request each. -/
def ShortState (a : Word) (m : Memory) : Prop :=
  (readLE m (a + 16#64) 8).toNat + 1 ≤ 57344 ∧ (readLE m (a + 48#64) 8).toNat + 1 ≤ 57344

/-- The lengths of the strings are in the state. -/
theorem short_state {a : Word} {n k : Nat} {bs cs : List (Word × Nat)} {m : Memory}
    (one : StringAt p H (a + 8#64) n bs m) (two : StringAt p H (a + 40#64) k cs m)
    (small : n + 1 ≤ 57344 ∧ k + 1 ≤ 57344) : ShortState a m := by
  have first := one.size
  have second := two.size
  rw [BitVec.add_assoc] at first second
  constructor
  · rw [show a + 16#64 = a + (8#64 + 8#64) from rfl, first, toNat_small (by omega)]
    exact small.1
  · rw [show a + 48#64 = a + (40#64 + 8#64) from rfl, second, toNat_small (by omega)]
    exact small.2

/-- The memory of the function's frame. -/
structure InvalidSaved (p : Permissions) (lib : Library) (cell : Word) (r : Nat → Word)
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
  /-- The caller's register 23. -/
  s23 : readLE heap (r 2 - 72#64) 8 = r 23
  /-- The copy of the guard. -/
  sg : readLE heap (r 2 - 88#64) 8 = readLE heap cell 8

/-- The frame survives a call that keeps its bytes. -/
theorem InvalidSaved.copied (h : InvalidSaved p lib cell r mid) (host : Host p lib cell heap)
    (code : Linked p CoreBlockRV64.image heap)
    (frame : Copy mid heap (r 2 - 88#64) (r 2 - 88#64) 88)
    (guard : Copy mid heap cell cell 8) : InvalidSaved p lib cell r heap := by
  obtain ⟨_, _, s1, s8, s9, s18, s19, s20, s21, s22, s23, sg⟩ := h
  constructor <;> rv_fact

/-- The registers while the function copies the reason of `n` bytes. -/
structure InvalidRegs (cell : Word) (n : Nat) (r u : Nat → Word) : Prop where
  /-- The stack pointer. -/
  u2 : u 2 = r 2 - 96#64
  /-- The state. -/
  u8 : u 8 = r 10
  /-- The reason. -/
  u9 : u 9 = r 12
  /-- The length of the reason. -/
  u19 : u 19 = BitVec.ofNat 64 n
  /-- The message. -/
  u20 : u 20 = r 13
  /-- The pointer to the guard. -/
  u21 : u 21 = cell
  /-- Registers that the function never touches. -/
  kept : Keeps [3, 4, 24, 25, 26, 27] u r

/-- The place for the reason is chosen, and the text may be stored. -/
structure InvalidStored (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell : Word)
    (n : Nat) (r : Nat → Word) (m : Memory) (u : Nat → Word) (heap : Memory) : Prop where
  /-- The frame. -/
  saved : InvalidSaved p lib cell r heap
  /-- The registers. -/
  regs : InvalidRegs cell n r u
  /-- The place and the changes so far. -/
  place : ∃ d, u 18 = d ∧ Storing p H (r 10 + 8#64) (r 2 - 4272#64, 4272) n 1 d m heap

/-- What the caller provides. A0 is the state, A1 the result code, A2 the
reason and A3 the message. -/
structure InvalidSite (p : Permissions) (H : Heap (Data p)) (n k : Nat) (r : Nat → Word)
    (m : Memory) : Prop where
  /-- The return address is even. -/
  link : (r 1).toNat % 2 = 0
  /-- The stack of the function and of the functions that it calls. -/
  stack : Owned p.readable p.writable 16 (r 2 - 4272#64, 4272)
  /-- The stack is in use. -/
  stackTaken : H.Owned m (r 2 - 4272#64) 4272
  /-- The state. -/
  state : FreshState p H (r 10) m
  /-- The state is not on the stack. -/
  gap : Apart (r 2 - 4272#64, 4272) (r 10, 72)
  /-- The reason. -/
  reason : Source p H (r 10 + 8#64) (r 12) (r 2 - 4272#64, 4272) n m
  /-- The message. -/
  message : Source p H (r 10 + 40#64) (r 13) (r 2 - 4272#64, 4272) k m
  /-- The reason is not inside the state. -/
  reasonGap : Apart (r 10, 72) (r 12, 32)
  /-- The message is not inside the state. -/
  messageGap : Apart (r 10, 72) (r 13, 32)
  /-- There is room for two blocks. -/
  room : ∃ j, H.room m (j + 2)

set_option maxRecDepth 65536 in
/-- The length and the zero byte of the reason. -/
theorem invalidMiddle (c : InvalidCopy) (small : n + 1 ≤ 57344)
    (object : Owned p.readable p.writable 8 (r 10 + 8#64, 32))
    (taken : H.Owned m (r 10 + 8#64) 32) (stackTaken : H.Owned m (r 2 - 4272#64) 4272)
    (gap : Apart (r 2 - 4272#64, 4272) (r 10 + 8#64, 32))
    (now : InvalidStored p lib H cell n r m u heap) :
    Leads p lib ⟨c.base + 78#64, u, heap⟩ (Reached (c.base + 88#64) fun w out =>
      InvalidSaved p lib cell r out ∧ InvalidRegs cell n r w ∧
      Since H [] [(r 10 + 8#64, 32), (r 2 - 4272#64, 4272)] 1 m out ∧
      ∃ bs, StringAt p H (r 10 + 8#64) n bs out ∧ ∀ b ∈ bs, Unused H m b) := by
  obtain ⟨saved, ⟨u2, u8, u9, u19, u20, u21, kept⟩, d, u18, place⟩ := now
  have code := saved.code
  have host := saved.host
  have host' := host
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes⟩ := host'
  have own := place.own object
  have gapText := place.clear stackTaken gap
  have behind := place.behind
  have byte := owned_slice own (o := n) (k := 1) (by omega)
  have part : Part (d + BitVec.ofNat 64 n, 1) (d, n + 1) := part_slice (by omega)
  have gapByte := gapText.mono_right part
  have guardByte : Apart (d + BitVec.ofNat 64 n, 1) (cell, 8) :=
    apart_fixed guardFixed byte.write .refl .refl
  have behindByte : Apart (d + BitVec.ofNat 64 n, 1) (r 10 + 16#64, 8) :=
    (behind.mono part).mono_right (by region)
  have frame : Part (r 2 - 88#64, 88) (r 2 - 4272#64, 4272) := by region
  have next : r 10 + 8#64 + 8#64 = r 10 + 16#64 := by
    rw [BitVec.add_assoc]
    rfl
  cases c
  case' block => have code' := code .blockInvalid
  case' tx => have code' := code .txInvalid
  all_goals
    simp only [InvalidCopy.base]
    rv_run code' 88
    refine leads_pause (known := fun fin => Changes [(r 10 + 16#64, 8),
      (d + BitVec.ofNat 64 n, 1)] heap fin ∧ readLE fin (r 10 + 16#64) 8 = BitVec.ofNat 64 n)
      ⟨by region, by rv_fact⟩ ?_
    rintro fin ⟨stores, size⟩
    have same := changes_frozen (p := p) stores (by simpa using ⟨by region, byte.write⟩)
    have saved := saved.copied (saved.host.frozen same) (saved.code.frozen same)
      (changes_copy stores (by
        simpa using ⟨by region, gapByte.symm.mono_right frame⟩))
      (changes_copy stores (by simpa using ⟨by region, guardByte⟩))
    rw [← next] at stores size
    obtain ⟨since, string⟩ := place.finish taken stackTaken gap stores size
    refine .done ⟨rfl, saved, ?_, since, string⟩
    constructor
    case kept =>
      dsimp only
      rv_keeps
    all_goals rv_fact

set_option maxRecDepth 65536 in
/-- The copy of the reason. -/
theorem invalidCopy (c : InvalidCopy) (pos : 0 < n)
    (source : Source p H (r 10 + 8#64) (r 12) (r 2 - 4272#64, 4272) n m)
    (stackTaken : H.Owned m (r 2 - 4272#64) 4272)
    (stack : Owned p.readable p.writable 16 (r 2 - 4272#64, 4272))
    (now : InvalidStored p lib H cell n r m u heap) :
    Leads p lib ⟨c.base + 208#64, u, heap⟩
      (Reached (c.base + 78#64) (InvalidStored p lib H cell n r m)) := by
  obtain ⟨e, ePtr, eSize, eOwn, eTaken, eStack, eObject⟩ := source.text
  obtain ⟨object, taken, gap, empty, sourceOwn, sourceTaken, sourceGap, apart, _, small, _⟩ :=
    source
  obtain ⟨saved, ⟨u2, u8, u9, u19, u20, u21, kept⟩, d, u18, place⟩ := now
  have code := saved.code
  have host := saved.host
  have host' := host
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes⟩ := host'
  have own := place.own object
  have gapText := place.clear stackTaken gap
  have part : Part (d, n) (d, n + 1) := .head (by omega)
  have ptr := place.ptr gap
  have ePtr' : readLE heap (r 12) 8 = e := by
    have := place.copy sourceTaken apart sourceGap
    rv_fact
  have eApart := (place.clear eTaken eObject.symm).symm
  have dst := owned_slice own (o := 0) (k := n) (by omega)
  have src := shown_slice eOwn.toShown (o := 0) (k := n) (by omega)
  rw [BitVec.add_zero] at dst src
  have behind := (place.behind.mono part).mono_right (.head (by decide : 8 ≤ 16))
  have saves (out : Memory) (new : Changes [(d, n), (r 2 - 4192#64, 4096)] heap out) :
      InvalidSaved p lib cell r out := by
    have same := changes_frozen (p := p) new (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨dst.write, by region⟩)
    refine saved.copied (host.frozen same) (code.frozen same) (changes_copy new ?_)
      (changes_copy new ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨(gapText.symm.mono part).mono_right (by region), by region⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨apart_fixed guardFixed own.write part .refl, by region⟩
  cases c
  case' block => have code' := code .blockInvalid
  case' tx => have code' := code .txInvalid
  all_goals
    simp only [InvalidCopy.base]
    rv_run code'
    refine leads_branch (fun yes => ?_) fun _ => ?_
    · obtain rfl : n = 1 := by
        have := congrArg BitVec.toNat yes
        rw [toNat_small (by omega)] at this
        exact this
      rv_run code' 78
      refine leads_pause (known := fun out => Changes [(d, 1), (r 2 - 4192#64, 4096)] heap out)
        (by region) ?_
      intro out stores
      refine .done ⟨rfl, saves out stores, ?_, d, by rv_fact,
        place.write stores (by decide) (by region)⟩
      constructor
      case kept =>
        dsimp only
        rv_keeps
      all_goals rv_fact
    · have wide : n < 2 ^ 64 := by omega
      have cut : Part (e, n) (e, n + 1) := .head (by omega)
      rv_run code' 78
      rv_call (leads_copy (n := n) (al := 1) (be := 1) bytes) with q out changes _
      rw [show r 2 - 96#64 - 4096#64 = r 2 - 4192#64 by rw [BitVec.sub_sub]; rfl] at changes
      have saved := saves out changes
      have ptr' := (place.write changes (by omega) (by region)).ptr gap
      have place := place.write changes (by omega) (by region)
      rv_run code' 78
      refine .done ⟨rfl, saved, ?_, d, by rv_fact, place⟩
      constructor
      case kept =>
        dsimp only
        rv_keeps
      all_goals rv_fact

set_option maxRecDepth 65536 in
/-- The request for a block for the reason. -/
theorem invalidBlock {cap : Nat} (c : InvalidCopy) (cover : lib.Covers (heapLibrary H))
    (source : Source p H (r 10 + 8#64) (r 12) (r 2 - 4272#64, 4272) n m)
    (stackTaken : H.Owned m (r 2 - 4272#64) 4272)
    (stack : Owned p.readable p.writable 16 (r 2 - 4272#64, 4272))
    (saved : InvalidSaved p lib cell r m) (regs : InvalidRegs cell n r u)
    (u22 : u 22 = BitVec.ofNat 64 cap) (u23 : u 23 = r 10 + 24#64)
    (fit : n ≤ cap) (small : cap + 1 ≤ 57344) :
    Leads p lib ⟨c.base + 164#64, u, m⟩
      (Reached (c.base + 208#64) (InvalidStored p lib H cell n r m)) := by
  obtain ⟨object, taken, gap, empty, _, _, _, _, _, _, room⟩ := source
  obtain ⟨u2, u8, u9, u19, u20, u21, kept⟩ := regs
  have code := saved.code
  have host := saved.host
  have host' := host
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes⟩ := host'
  have one := units_one small
  have limit : cap + 1 ≤ largeLimit := by
    unfold largeLimit
    omega
  have pos : 0 < cap + 1 := by omega
  have room' : ∃ k, H.room m (k + units (cap + 1)) := by rwa [one]
  have part : Part (r 2 - 4192#64, 4096) (r 2 - 4272#64, 4272) := by region
  have frame : Part (r 2 - 88#64, 88) (r 2 - 4272#64, 4272) := by region
  have next : r 10 + 8#64 + 16#64 = r 10 + 24#64 := by
    rw [BitVec.add_assoc]
    rfl
  rw [next] at empty
  cases c
  case' block => have code' := code .blockInvalid
  case' tx => have code' := code .txInvalid
  all_goals
    simp only [InvalidCopy.base]
    rv_run code' 208
    rw [show BitVec.ofNat 64 cap + 1#64 = BitVec.ofNat 64 (cap + 1) from
      (BitVec.ofNat_add ..).symm, toInt_small (by omega)]
    refine leads_branch (fun yes => absurd yes (by omega)) fun _ => ?_
    rv_run code' 208
    rv_heap (leads_new (n := cap + 1) cover) with q out same keeps _
    have grant : H.Grant [(r 2 - 96#64 - 4096#64, 4096)] m out (cap + 1) (q 10) := by
      assumption
    rw [show r 2 - 96#64 - 4096#64 = r 2 - 4192#64 by rw [BitVec.sub_sub]; rfl] at grant
    obtain ⟨d, q10⟩ : ∃ d, q 10 = d := ⟨_, rfl⟩
    rw [q10] at grant
    have step := Since.grant grant
    have saved := saved.copied (by assumption) (by assumption)
      (step.copy (taken_part stackTaken frame) (by simpa using by region))
      (fixed_copy same guardFixed)
    have still : readLE out (r 10 + 8#64) 8 = r 10 + 24#64 := by
      have := step.copy taken (by simpa using gap.mono part)
      rv_fact
    have code := saved.code
    have host := saved.host
    first
      | have code' := code .blockInvalid
        rv_run code' 208
      | have code' := code .txInvalid
        rv_run code' 208
    rv_run code' 208
    refine leads_pause (known := fun fin => Changes [(r 10 + 8#64, 32)] out fin ∧
      readLE fin (r 10 + 8#64) 8 = d ∧ readLE fin (r 10 + 24#64) 8 = BitVec.ofNat 64 cap)
      ⟨by region, by rv_fact, by rv_fact⟩ ?_
    rintro fin ⟨stores, ptr, full⟩
    have same := changes_frozen (p := p) stores (by simpa using object.write)
    have saved := saved.copied (saved.host.frozen same) (saved.code.frozen same)
      (changes_copy stores (by simpa using gap.symm.mono_right frame))
      (changes_copy stores (by simpa using by region))
    rw [← next] at full
    have place := Storing.block (n := n) (s := (r 2 - 4272#64, 4272)) .refl grant part taken
      stores fit limit ptr full
    rw [one] at place
    refine .done ⟨rfl, saved, ?_, d, by rv_fact, place⟩
    constructor
    case kept =>
      dsimp only
      rv_keeps
    all_goals rv_fact

/-- A word below 2^32 is its low half. -/
theorem low_half {x : Word} (small : x.toNat < 2 ^ 32) :
    ((x >>> 0).setWidth 32).setWidth 64 = x := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.ushiftRight_zero]
  omega

/-- The memory `m1` in which the function starts to copy. Only the result code and
the frame are new. -/
structure InvalidBegun (p : Permissions) (H : Heap (Data p)) (r : Nat → Word) (m m1 : Memory) :
    Prop where
  /-- The changes. -/
  step : Since H [] [(r 10 + 4#64, 4), (r 2 - 4272#64, 4272)] 0 m m1
  /-- The result code. -/
  result : readLE m1 (r 10 + 4#64) 4 = r 11

set_option maxRecDepth 65536 in
/-- The choice of the place for the reason. -/
theorem invalidStart (c : InvalidCopy) (host : Host p lib cell m)
    (code : Linked p CoreBlockRV64.image m) (cover : lib.Covers (heapLibrary H))
    (site : InvalidSite p H n k r m) (result : (r 11).toNat < 2 ^ 32) :
    Leads p lib ⟨c.base, r, m⟩ (Reached (if n = 0 then c.base + 78#64 else c.base + 208#64)
      fun u heap => ∃ m1, InvalidBegun p H r m m1 ∧ InvalidStored p lib H cell n r m1 u heap) := by
  obtain ⟨link, stack, stackTaken, state, gap, reason, message, reasonGap, messageGap, room⟩ :=
    site
  obtain ⟨e, ePtr, eSize, eOwn, eTaken, eStack, eObject⟩ := reason.text
  have reason' := reason
  obtain ⟨object, taken, _, empty, sourceOwn, sourceTaken, sourceGap, apart, _, small, _⟩ :=
    reason'
  obtain ⟨state, stateTaken, _, _, _⟩ := state
  have host' := host
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes⟩ := host'
  have ne : r 12 ≠ r 10 + 8#64 := fun eq => apart (r 12) (by
    rw [Hits, eq, BitVec.sub_self]
    change 0 < 32
    decide) (by
    rw [Hits, BitVec.sub_self]
    change 0 < 32
    decide)
  have next : r 10 + 8#64 + 16#64 = r 10 + 24#64 := by
    rw [BitVec.add_assoc]
    rfl
  rw [next] at empty
  cases c
  case' block => have code' := code .blockInvalid
  case' tx => have code' := code .txInvalid
  all_goals
    simp only [InvalidCopy.base]
    rv_run code' 78 208
    refine leads_branch (fun yes => absurd yes ne) fun _ => ?_
    rv_run code' 78 208
    rv_run code' 78 208
    rw [toNat_small (by omega)]
    refine leads_pause (known := fun mid => InvalidSaved p lib cell r mid ∧
      readLE mid (r 10 + 8#64) 8 = r 10 + 24#64 ∧ readLE mid (r 10 + 4#64) 4 = r 11 ∧
      Changes [(r 10 + 4#64, 4), (r 2 - 4272#64, 4272)] m mid)
      ⟨?_, by rv_fact, ?_, by region⟩ ?_
    · constructor <;> rv_fact
    · rv_fact
      exact low_half result
    rintro mid ⟨saved, ptr, code1, old⟩
    have own : ∀ q ∈ [(r 10 + 4#64, 4), (r 2 - 4272#64, 4272)], H.Owned m q.1 q.2 := by
      simpa using ⟨stateTaken.field 4 4 (by decide), stackTaken⟩
    have step := Since.changes old own
    have begun : InvalidBegun p H r m mid := ⟨step, code1⟩
    have offReason : ∀ q ∈ [(r 10 + 4#64, 4), (r 2 - 4272#64, 4272)], Apart q (r 12, 32) := by
      simpa using ⟨reasonGap.mono (by region), sourceGap⟩
    have offNew : ∀ q ∈ [(r 10 + 4#64, 4), (r 2 - 4272#64, 4272)],
        Apart q (r 10 + 8#64, 32) := by
      simpa using ⟨by region, by region⟩
    have room' : ∃ k, H.room mid (k + 1) := room.elim fun j all => ⟨j + 1, step.room _ all⟩
    have source := reason.moved step offNew offReason room'
    have stackTaken := step.owned stackTaken
    have code := saved.code
    have host := saved.host
    have one := code .blockInvalid
    have two := code .txInvalid
    refine leads_branch (fun short => ?_) fun long => ?_
    · rw [← next] at ptr
      have place := Storing.short (H := H) (m := mid) (s := (r 2 - 4272#64, 4272))
        (Since.refl.less (Nat.zero_le 1)) short ptr
      rw [next] at place
      first | rv_run one 78 208 | rv_run two 78 208
      refine leads_branch (fun none => ?_) fun some => ?_
      · rw [ite_eq_left (ofNat_zero (by omega) none)]
        refine .done ⟨rfl, mid, begun, saved, ?_, _, by rv_fact, place⟩
        constructor
        case kept =>
          dsimp only
          rv_keeps
        all_goals rv_fact
      · rw [ite_eq_right fun zero => some (by rw [zero])]
        refine .done ⟨rfl, mid, begun, saved, ?_, _, by rv_fact, place⟩
        constructor
        case kept =>
          dsimp only
          rv_keeps
        all_goals rv_fact
    · rw [ite_eq_right (by omega)]
      first | rv_run one 78 208 | rv_run two 78 208
      rw [toInt_small (by omega)]
      refine leads_branch (fun yes => absurd yes (by omega)) fun _ => ?_
      first | rv_run one 78 208 164 | rv_run two 78 208 164
      rw [toNat_small (by omega)]
      refine leads_branch (fun few => ?_) fun many => ?_
      · first | rv_run one 78 208 164 | rv_run two 78 208 164
        first
          | change Leads p lib ⟨InvalidCopy.block.base + 164#64, _, _⟩ _
            refine (invalidBlock (cap := 30) .block cover source stackTaken stack saved ?_
              (by rv_fact) (by rv_fact) (by omega) (by decide)).mono
              fun t ⟨pc, now⟩ => ⟨pc, mid, begun, now⟩
          | change Leads p lib ⟨InvalidCopy.tx.base + 164#64, _, _⟩ _
            refine (invalidBlock (cap := 30) .tx cover source stackTaken stack saved ?_
              (by rv_fact) (by rv_fact) (by omega) (by decide)).mono
              fun t ⟨pc, now⟩ => ⟨pc, mid, begun, now⟩
        constructor
        case kept => rv_keeps
        all_goals rv_fact
      · first | rv_run one 78 208 164 | rv_run two 78 208 164
        first
          | change Leads p lib ⟨InvalidCopy.block.base + 164#64, _, _⟩ _
            refine (invalidBlock (cap := n) .block cover source stackTaken stack saved ?_
              (by rv_fact) (by rv_fact) (le_refl _) small).mono
              fun t ⟨pc, now⟩ => ⟨pc, mid, begun, now⟩
          | change Leads p lib ⟨InvalidCopy.tx.base + 164#64, _, _⟩ _
            refine (invalidBlock (cap := n) .tx cover source stackTaken stack saved ?_
              (by rv_fact) (by rv_fact) (le_refl _) small).mono
              fun t ⟨pc, now⟩ => ⟨pc, mid, begun, now⟩
        constructor
        case kept => rv_keeps
        all_goals rv_fact

set_option maxRecDepth 65536 in
/-- The copy of the message, the mode and the return. -/
theorem invalidEnd {m1 : Memory} (c : InvalidCopy) (cover : lib.Covers (heapLibrary H))
    (site : InvalidSite p H n k r m) (begun : InvalidBegun p H r m m1)
    (saved : InvalidSaved p lib cell r mid) (regs : InvalidRegs cell n r u)
    (step : Since H [] [(r 10 + 8#64, 32), (r 2 - 4272#64, 4272)] 1 m1 mid)
    (string : StringAt p H (r 10 + 8#64) n bs mid) (new : ∀ b ∈ bs, Unused H m1 b) :
    Leads p lib ⟨c.base + 88#64, u, mid⟩
      (Handed H ⟨c.base, r, m⟩ [(r 10, 72), (r 2 - 4272#64, 4272)] fun q heap =>
        q 10 = 0#64 ∧ (Since H [] [(r 10, 72), (r 2 - 4272#64, 4272)] 2 m heap ∧
        ShortState (r 10) heap) ∧ RejectedState p H (r 10) (r 11) m heap) := by
  have small := And.intro site.reason.small site.message.small
  obtain ⟨link, stack, stackTaken, ⟨state, taken, mode, _, _⟩, gap, _, message, _, messageGap,
    room⟩ := site
  obtain ⟨first, result⟩ := begun
  obtain ⟨u2, u8, u9, u19, u20, u21, kept⟩ := regs
  have code := saved.code
  have host := saved.host
  have host' := host
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes⟩ := host'
  have total : Since H [] [(r 10 + 4#64, 36), (r 2 - 4272#64, 4272)] 1 m mid := by
    refine ((first.parts ?_).trans step (by simp) ?_).less (le_refl _)
    · simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
        forall_eq_or_imp, forall_eq]
      exact ⟨.inl (by region), .inr .refl⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
        forall_eq_or_imp, forall_eq]
      exact ⟨.inl (.inl (by region)), .inl (.inr .refl)⟩
  have offMessage : ∀ q ∈ [(r 10 + 4#64, 36), (r 2 - 4272#64, 4272)], Apart q (r 13, 32) := by
    simpa using ⟨messageGap.mono (by region), message.sourceGap⟩
  have offNew : ∀ q ∈ [(r 10 + 4#64, 36), (r 2 - 4272#64, 4272)],
      Apart q (r 10 + 40#64, 32) := by
    simpa using ⟨by region, by region⟩
  have source := message.moved total offNew offMessage
    (room.elim fun j all => ⟨j, total.room _ all⟩)
  have source := source.part (t := (r 2 - 4272#64, 4176)) (.head (by decide))
  have stackMid := total.owned stackTaken
  have site' (w : Nat → Word) (w1 : (w 1).toNat % 2 = 0) (w2 : w 2 = r 2 - 96#64)
      (w10 : w 10 = r 10 + 40#64) (w11 : w 11 = r 13) : AssignSite p H k w mid := by
    have eq : r 2 - 96#64 - 4176#64 = r 2 - 4272#64 := by
      rw [BitVec.sub_sub]
      rfl
    refine ⟨w1, ?_, ?_, ?_⟩ <;> rw [w2, eq]
    · region
    · exact stackMid.head _ (by decide)
    · rwa [w10, w11]
  have after (out : Memory) (cs : List (Word × Nat))
      (second : Since H [] [(r 10 + 40#64, 32), (r 2 - 4272#64, 4176)] 1 mid out)
      (text : StringAt p H (r 10 + 40#64) k cs out) (fresh : ∀ q ∈ cs, Unused H mid q)
      (host : Host p lib cell out) (code : Linked p CoreBlockRV64.image out)
      (same : Frozen p mid out) : InvalidSaved p lib cell r out ∧ readLE out (r 10) 4 = 0#64 ∧
        ∀ fin, Changes [(r 10, 4)] out fin → readLE fin (r 10) 4 = 1#64 →
          (Since H [] [(r 10, 72), (r 2 - 4272#64, 4272)] 2 m fin ∧ ShortState (r 10) fin) ∧
          RejectedState p H (r 10) (r 11) m fin := by
    have all : Since H [] [(r 10 + 4#64, 68), (r 2 - 4272#64, 4272)] 2 m out := by
      refine ((total.parts ?_).trans second (by simp) ?_).less (le_refl _)
      · simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
          forall_eq_or_imp, forall_eq]
        exact ⟨.inl (by region), .inr .refl⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
          forall_eq_or_imp, forall_eq]
        exact ⟨.inl (.inl (by region)), .inl (.inr (by region))⟩
    have takenMid := total.owned taken
    have takenOut := all.owned taken
    have none : readLE out (r 10) 4 = 0#64 := by
      have := all.copy (taken.head 4 (by decide)) (by simpa using ⟨by region, by region⟩)
      rv_fact
    refine ⟨saved.copied host code (second.copy (taken_part stackMid (by region))
      (by simpa using ⟨by region, by region⟩)) (fixed_copy same guardFixed), none,
      fun fin stores now => ?_⟩
    have last : Since H [] [(r 10, 4)] 0 out fin :=
      .changes stores (by simpa using takenOut.head 4 (by decide))
    have code1 : readLE fin (r 10 + 4#64) 4 = r 11 := by
      have one := step.copy ((first.owned taken).field 4 4 (by decide))
        (by simpa using ⟨by region, by region⟩)
      have two := second.copy (takenMid.field 4 4 (by decide))
        (by simpa using ⟨by region, by region⟩)
      have three := last.copy (takenOut.field 4 4 (by decide)) (by simpa using by region)
      rw [← result]
      rv_fact
    have string' := (string.since second (takenMid.field 8 32 (by decide)) (by
      simpa using ⟨by region, by region⟩)).since last (takenOut.field 8 32 (by decide))
        (by simpa using by region)
    have text' := text.since last (takenOut.field 40 32 (by decide)) (by simpa using by region)
    refine ⟨⟨((all.parts ?_).trans last (by simp) ?_).less (le_refl _),
      short_state string' text' small⟩, now, code1, n, k, bs, cs, string', text',
      fun q mem => (new q mem).since first, fun q mem => (fresh q mem).since total,
      fun q one b two => (fresh q one).apart (string.used b two).2⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
        forall_eq_or_imp, forall_eq]
      exact ⟨.inl (by region), .inr .refl⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
        forall_eq]
      exact .inl (.inl (by region))
  have one := code .blockInvalid
  have two := code .txInvalid
  cases c
  all_goals
    simp only [InvalidCopy.base]
    first | rv_run one | rv_run two
    rv_heap (leads_assign (cell := cell) host code cover (site' _ ?_ ?_ ?_ ?_)) with
      q out same keeps ⟨second, cs, text, fresh⟩
    rw [show r 2 - 96#64 - 4176#64 = r 2 - 4272#64 by rw [BitVec.sub_sub]; rfl] at second
    obtain ⟨saved, mode, finish⟩ := after out cs second text fresh (by assumption) (by assumption)
      same
    have code := saved.code
    have host := saved.host
    have one := code .blockInvalid
    have two := code .txInvalid
    obtain ⟨_, _, s1, s8, s9, s18, s19, s20, s21, s22, s23, sg⟩ := saved
    iterate 3 first | rv_run one | rv_run two
    refine leads_pause (known := fun fin => Changes [(r 10, 4)] out fin ∧
      readLE fin (r 10) 4 = 1#64) ⟨by region, by rv_fact; rfl⟩ ?_
    rintro fin ⟨stores, now⟩
    obtain ⟨since, rejected⟩ := finish fin stores now
    exact handed_back link rfl (by rv_fact) (by rv_keeps) since.1.keeps
      ⟨by rv_fact, since, rejected⟩

/-- `ValidationState::Invalid` records a rejection and returns false. -/
theorem leads_invalid (c : InvalidCopy) (host : Host p lib cell m)
    (code : Linked p CoreBlockRV64.image m) (cover : lib.Covers (heapLibrary H))
    (site : InvalidSite p H n k r m) (result : (r 11).toNat < 2 ^ 32) :
    Leads p lib ⟨c.base, r, m⟩
      (Handed H ⟨c.base, r, m⟩ [(r 10, 72), (r 2 - 4272#64, 4272)] fun q heap =>
        q 10 = 0#64 ∧ (Since H [] [(r 10, 72), (r 2 - 4272#64, 4272)] 2 m heap ∧
        ShortState (r 10) heap) ∧ RejectedState p H (r 10) (r 11) m heap) := by
  have stack := site.stack
  have object := site.reason.object
  have stored : Leads p lib ⟨c.base, r, m⟩ (Reached (c.base + 78#64) fun u heap =>
      ∃ m1, InvalidBegun p H r m m1 ∧ InvalidStored p lib H cell n r m1 u heap) := by
    refine (invalidStart c host code cover site result).bind ?_
    rintro ⟨_, u, heap⟩ ⟨pc, m1, begun, now⟩
    dsimp only at pc now
    subst pc
    by_cases none : n = 0
    · rw [ite_eq_left none]
      exact .done ⟨rfl, m1, begun, now⟩
    · rw [ite_eq_right none]
      refine (invalidCopy c (by omega) ?_ (begun.step.owned site.stackTaken) stack now).mono
        fun t ⟨pc, now⟩ => ⟨pc, m1, begun, now⟩
      refine site.reason.moved begun.step ?_ ?_
        (site.room.elim fun j all => ⟨j + 1, begun.step.room _ all⟩)
      · have := site.gap
        simpa using ⟨by region, by region⟩
      · simpa using ⟨site.reasonGap.mono (by region), site.reason.sourceGap⟩
  refine stored.bind ?_
  rintro ⟨_, u, heap⟩ ⟨pc, m1, begun, now⟩
  dsimp only at pc now
  subst pc
  refine (invalidMiddle c site.reason.small object (begun.step.owned site.reason.taken)
    (begun.step.owned site.stackTaken) site.reason.gap now).bind ?_
  rintro ⟨_, u, mid⟩ ⟨pc, saved, regs, step, bs, string, new⟩
  dsimp only at pc saved regs step string
  subst pc
  exact invalidEnd c cover site begun saved regs step string new

end BtcLean.Impl.ISA.RV64.Chain
