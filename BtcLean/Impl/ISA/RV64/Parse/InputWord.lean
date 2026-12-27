import BtcLean.Impl.ISA.RV64.Parse.InputHash

/-!
  # The two numbers of an input in Core on RV64

  Checked claims:
  * `inputIndex`, `inputSequence`: the function copies the next four bytes of
    the stream to its stack, or it throws.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE put)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Chain Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {cell kind v a b h e f : Word}
  {size n goal c d : Nat} {rest rest' : List UInt8} {heap heap' m out : Memory}
  {r u w : Nat → Word} {S : List (Word × Nat)}

/-- The next four bytes of the stream are at `x` on the stack, and the function
has reached `join`. Or the stream was too short, and the function has thrown. -/
def InputWord (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell kind v : Word)
    (r : Nat → Word) (a b h e : Word) (size n goal : Nat) (heap : Memory) (c : Nat)
    (rest : List UInt8) (m : Memory) (x join : Word) (t : State) : Prop :=
  (t.pc = coreRV64ReadInputsBase + join ∧ 4 ≤ rest.length ∧ Spells x (rest.take 4) t.mem ∧
    Since H [] [(a, 32), (r 2 - 144#64, 8)] 0 m t.mem ∧
    InputMid p lib H cell kind v r a b h e size n goal heap c (rest.drop 4) t.regs t.mem) ∨
  (rest.length < 4 ∧ Thrown t)

/-- The stores to the stream behind the copy of the four bytes. The stream had
reached the byte `pos`. -/
theorem inputTaken {x join : Word} {pos j : Nat} (site : ReaderSite p r a b h size 4624 24)
    (spot : RowSpot H r a b h size 4624 104 e heap)
    (stackTaken : H.Owned heap (r 2 - 4624#64) 4624) (headerTaken : H.Owned heap h 24)
    (s : InputMid p lib H cell kind v r a b h e size n goal heap c rest u m)
    (inside : Part (x, 4) (r 2 - 144#64, 8)) (enough : 4 ≤ rest.length)
    (fit : pos + rest.length ≤ size) (spells : Spells (b + BitVec.ofNat 64 pos) rest m)
    (step : Since H [] [(r 2 - 144#64, 8)] 0 m heap') (text : Spells x (rest.take 4) heap')
    (env : ParseHost p lib H cell kind v out) (stores : Changes [(a, 32)] heap' out)
    (first : readLE out a 8 = b)
    (last : readLE out (a + 8#64) 8 = b + BitVec.ofNat 64 (j + (rest.length - 4)))
    (next : readLE out (a + 24#64) 8 = BitVec.ofNat 64 j)
    (place : j = pos + 4 ∨ j = 0 ∧ rest.length = 4) (regs : InputRegs r h goal w)
    (w25 : w 25 = e + 104#64) :
    InputWord p lib H cell kind v r a b h e size n goal heap c rest m x join
      ⟨coreRV64ReadInputsBase + join, w, out⟩ := by
  have ⟨link, stack, object, one, two, three, four, five, six, seven, eight⟩ := site
  have ⟨place', objectTaken, dataTaken, _⟩ := s.feed
  have locals : Part (r 2 - 144#64, 8) (r 2 - 4624#64, 4624) := by region
  have ⟨_, _, offStream, _, _, _, _⟩ := spot
  have written := Since.changes (H := H) stores (by simpa using step.owned objectTaken)
  have both : Since H [] [(a, 32), (r 2 - 144#64, 8)] (0 + 0) m out :=
    (step.parts (by simp [Part.refl])).after written (by simp [Covered, Part.refl])
  have mine : H.Owned m (r 2 - 144#64) 8 := s.step.owned (taken_part stackTaken locals)
  have same := written.copy (taken_part (step.owned mine) inside)
    (by simpa using ((one.mono locals).mono inside).symm)
  exact .inl ⟨rfl, enough, text.copied same (by simp), both, s.next site spot stackTaken headerTaken
    both (by simp [Covered, Part.refl]) env (StreamBlock.advance place' spells fit enough
      (both.copy dataTaken (by simpa using ⟨place'.off, two.mono locals⟩)) (both.owned objectTaken)
      (both.owned dataTaken) first last next place) regs w25⟩

set_option maxRecDepth 65536 in
/-- The stores to the stream behind the copy of the number of the spent output. -/
private theorem inputIndexStream {pos : Nat} {u0 : Nat → Word}
    (site : ReaderSite p r a b h size 4624 24)
    (spot : RowSpot H r a b h size 4624 104 e heap)
    (stackTaken : H.Owned heap (r 2 - 4624#64) 4624) (headerTaken : H.Owned heap h 24)
    (s : InputMid p lib H cell kind v r a b h e size n goal heap c rest u0 m)
    (long : 4 ≤ rest.length) (fit : pos + rest.length ≤ size)
    (spells : Spells (b + BitVec.ofNat 64 pos) rest m)
    (step : Since H [] [(r 2 - 144#64, 8)] 0 m heap')
    (text : Spells (r 2 - 140#64) (rest.take 4) heap') (env : ParseHost p lib H cell kind v heap')
    (feed : StreamAt p H a b size rest heap')
    (next : readLE heap' (a + 24#64) 8 = BitVec.ofNat 64 pos)
    (regs : InputRegs r h goal u) (u25 : u 25 = e + 104#64)
    (u10 : u 10 = BitVec.ofNat 64 (pos + rest.length)) (u11 : u 11 = b)
    (u12 : u 12 = BitVec.ofNat 64 (pos + 4)) (u13 : u 13 = a)
    (u16 : u 16 = b + BitVec.ofNat 64 (pos + rest.length)) :
    Leads p lib ⟨coreRV64ReadInputsBase + 550#64, u, heap'⟩ (InputWord p lib H cell kind v r a b h
      e size n goal heap c rest m (r 2 - 140#64) 556#64) := by
  have ⟨host, fail, heaps, code, known, _, _, _, _⟩ := env
  have ⟨u2, u8, u9, u19, u20, u21, u23, kept⟩ := regs
  have ⟨⟨streamOwned, data, off, limit⟩, objectTaken, dataTaken, pos', fit', sfirst, slast, next',
    spells'⟩ := feed
  unfold streamLimit at limit
  obtain rfl : pos' = pos := by
    have := congrArg BitVec.toNat (next'.symm.trans next)
    rwa [toNat_small (by omega), toNat_small (by omega)] at this
  have ⟨link, stack, object, one, two, three, four, five, six, seven, eight⟩ := site
  have code' := code .readInputs
  rv_run code'
  refine leads_branch (fun same => ?_) fun _ => ?_
  · have full : rest.length = 4 := by
      have := congrArg BitVec.toNat same
      rw [toNat_small (by omega), toNat_small (by omega)] at this
      omega
    rv_run code'
    refine leads_branch (fun empty => ?_) fun _ => ?_
    · exact absurd empty (by bv_omega)
    rv_run code' 556
    refine .done (inputTaken (j := 0) site spot stackTaken headerTaken s (by region) long fit spells
      step text env ?_ ?_ ?_ ?_ (.inr ⟨rfl, full⟩) ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ ?_) <;>
      try rv_fact
    simp [full]
  · rv_run code' 556
    refine .done (inputTaken (j := pos' + 4) site spot stackTaken headerTaken s (by region) long fit
      spells step text env ?_ ?_ ?_ ?_ (.inl rfl) ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ ?_) <;>
      try rv_fact
    rw [show pos' + 4 + (rest.length - 4) = pos' + rest.length by omega]

set_option maxRecDepth 65536 in
/-- The number of the spent output. -/
theorem inputIndex (site : ReaderSite p r a b h size 4624 24)
    (spot : RowSpot H r a b h size 4624 104 e heap)
    (stackTaken : H.Owned heap (r 2 - 4624#64) 4624) (headerTaken : H.Owned heap h 24)
    (s : InputMid p lib H cell kind v r a b h e size n goal heap c rest u m)
    (left : Room H m (failRoom + 1)) :
    Leads p lib ⟨coreRV64ReadInputsBase + 438#64, u, m⟩
      (InputWord p lib H cell kind v r a b h e size
      n goal heap c rest m (r 2 - 140#64) 556#64) := by
  have ⟨env, regs, u25, feed, pair, step, last, count⟩ := s
  have ⟨host, fail, heaps, code, known, _, _, _, _⟩ := env
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, _⟩ := host
  have ⟨link, stack, object, one, two, three, four, five, six, seven, eight⟩ := site
  have ⟨u2, u8, u9, u19, u20, u21, u23, kept⟩ := regs
  have ⟨pairShown, pairTaken, target⟩ := pair
  have ⟨⟨streamOwned, data, off, limit⟩, objectTaken, dataTaken, pos, fit, sfirst, slast, next,
    spells⟩ := feed
  unfold streamLimit at limit
  have stack1 := step.owned stackTaken
  have code' := code .readInputs
  rv_run code'
  refine leads_branch (fun _ => ?_) fun no => ?_
  swap
  · rw [toNat_small (by omega)] at no
    omega
  rv_run code'
  rw [add_sub_cancel_word, word_add, toNat_small (by omega), toNat_small (by omega)]
  refine leads_branch (fun few => ?_) fun enough => ?_
  · rv_fail .readInputs using code fail from stack1, left
    exact .inr ⟨by omega, thrown⟩
  have long : 4 ≤ rest.length := by omega
  rv_run code' 518
  rw [BitVec.add_comm (BitVec.ofNat 64 pos) b]
  have src : Shown p.readable 1 (b + BitVec.ofNat 64 pos, 4) := shown_slice data (by omega)
  have offSrc : Apart (r 2 - 4624#64, 4624) (b + BitVec.ofNat 64 pos, 4) :=
    two.mono_right (part_slice (by omega))
  generalize start : b + BitVec.ofNat 64 pos = q at spells src offSrc ⊢
  rv_run code' 550
  refine leads_pause (known := fun out => Changes [(r 2 - 144#64, 8)] m out ∧
    Copy m out (r 2 - 140#64) q 4 ∧ ParseHost p lib H cell kind v out)
    ⟨by region, copy_reads fun i lt => ?_, env⟩ fun m1 ⟨stores, copied, env⟩ => ?_
  · interval_cases i <;> (rv_fact; exact byte_back)
  have step1 := Since.changes (H := H) stores (by simpa using taken_part stack1 (by region))
  have text : Spells (r 2 - 140#64) (rest.take 4) m1 := (spells.take 4).copied copied (by simp)
  rw [← start] at spells
  refine inputIndexStream site spot stackTaken headerTaken s long fit spells step1 text env
    (feed.since step1 (by simpa using by region) (by simpa using by region)) ?_
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ ?_ ?_ ?_ ?_ ?_ ?_ <;> try rv_fact

set_option maxRecDepth 65536 in
/-- The stores to the stream behind the copy of the sequence number. -/
private theorem inputSequenceStream {pos : Nat} {u0 : Nat → Word}
    (site : ReaderSite p r a b h size 4624 24)
    (spot : RowSpot H r a b h size 4624 104 e heap)
    (stackTaken : H.Owned heap (r 2 - 4624#64) 4624) (headerTaken : H.Owned heap h 24)
    (s : InputMid p lib H cell kind v r a b h e size n goal heap c rest u0 m)
    (long : 4 ≤ rest.length) (fit : pos + rest.length ≤ size)
    (spells : Spells (b + BitVec.ofNat 64 pos) rest m)
    (step : Since H [] [(r 2 - 144#64, 8)] 0 m heap')
    (text : Spells (r 2 - 144#64) (rest.take 4) heap') (env : ParseHost p lib H cell kind v heap')
    (feed : StreamAt p H a b size rest heap')
    (next : readLE heap' (a + 24#64) 8 = BitVec.ofNat 64 pos)
    (regs : InputRegs r h goal u) (u25 : u 25 = e + 104#64)
    (u10 : u 10 = BitVec.ofNat 64 (pos + rest.length)) (u11 : u 11 = b)
    (u12 : u 12 = BitVec.ofNat 64 (pos + 4)) (u13 : u 13 = a)
    (u16 : u 16 = b + BitVec.ofNat 64 (pos + rest.length)) :
    Leads p lib ⟨coreRV64ReadInputsBase + 684#64, u, heap'⟩ (InputWord p lib H cell kind v r a b h
      e size n goal heap c rest m (r 2 - 144#64) 690#64) := by
  have ⟨host, fail, heaps, code, known, _, _, _, _⟩ := env
  have ⟨u2, u8, u9, u19, u20, u21, u23, kept⟩ := regs
  have ⟨⟨streamOwned, data, off, limit⟩, objectTaken, dataTaken, pos', fit', sfirst, slast, next',
    spells'⟩ := feed
  unfold streamLimit at limit
  obtain rfl : pos' = pos := by
    have := congrArg BitVec.toNat (next'.symm.trans next)
    rwa [toNat_small (by omega), toNat_small (by omega)] at this
  have ⟨link, stack, object, one, two, three, four, five, six, seven, eight⟩ := site
  have code' := code .readInputs
  rv_run code'
  refine leads_branch (fun same => ?_) fun _ => ?_
  · have full : rest.length = 4 := by
      have := congrArg BitVec.toNat same
      rw [toNat_small (by omega), toNat_small (by omega)] at this
      omega
    rv_run code'
    refine leads_branch (fun empty => ?_) fun _ => ?_
    · exact absurd empty (by bv_omega)
    rv_run code' 690
    refine .done (inputTaken (j := 0) site spot stackTaken headerTaken s (by region) long fit spells
      step text env ?_ ?_ ?_ ?_ (.inr ⟨rfl, full⟩) ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ ?_) <;>
      try rv_fact
    simp [full]
  · rv_run code' 690
    refine .done (inputTaken (j := pos' + 4) site spot stackTaken headerTaken s (by region) long fit
      spells step text env ?_ ?_ ?_ ?_ (.inl rfl) ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ ?_) <;>
      try rv_fact
    rw [show pos' + 4 + (rest.length - 4) = pos' + rest.length by omega]

set_option maxRecDepth 65536 in
/-- The sequence number. -/
theorem inputSequence (site : ReaderSite p r a b h size 4624 24)
    (spot : RowSpot H r a b h size 4624 104 e heap)
    (stackTaken : H.Owned heap (r 2 - 4624#64) 4624) (headerTaken : H.Owned heap h 24)
    (s : InputMid p lib H cell kind v r a b h e size n goal heap c rest u m)
    (left : Room H m (failRoom + 1)) :
    Leads p lib ⟨coreRV64ReadInputsBase + 572#64, u, m⟩
      (InputWord p lib H cell kind v r a b h e size
      n goal heap c rest m (r 2 - 144#64) 690#64) := by
  have ⟨env, regs, u25, feed, pair, step, last, count⟩ := s
  have ⟨host, fail, heaps, code, known, _, _, _, _⟩ := env
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, _⟩ := host
  have ⟨link, stack, object, one, two, three, four, five, six, seven, eight⟩ := site
  have ⟨u2, u8, u9, u19, u20, u21, u23, kept⟩ := regs
  have ⟨pairShown, pairTaken, target⟩ := pair
  have ⟨⟨streamOwned, data, off, limit⟩, objectTaken, dataTaken, pos, fit, sfirst, slast, next,
    spells⟩ := feed
  unfold streamLimit at limit
  have stack1 := step.owned stackTaken
  have code' := code .readInputs
  rv_run code'
  refine leads_branch (fun _ => ?_) fun no => ?_
  swap
  · rw [toNat_small (by omega)] at no
    omega
  rv_run code'
  rw [add_sub_cancel_word, word_add, toNat_small (by omega), toNat_small (by omega)]
  refine leads_branch (fun few => ?_) fun enough => ?_
  · rv_fail .readInputs using code fail from stack1, left
    exact .inr ⟨by omega, thrown⟩
  have long : 4 ≤ rest.length := by omega
  rv_run code' 652
  rw [BitVec.add_comm (BitVec.ofNat 64 pos) b]
  have src : Shown p.readable 1 (b + BitVec.ofNat 64 pos, 4) := shown_slice data (by omega)
  have offSrc : Apart (r 2 - 4624#64, 4624) (b + BitVec.ofNat 64 pos, 4) :=
    two.mono_right (part_slice (by omega))
  generalize start : b + BitVec.ofNat 64 pos = q at spells src offSrc ⊢
  rv_run code' 684
  refine leads_pause (known := fun out => Changes [(r 2 - 144#64, 8)] m out ∧
    Copy m out (r 2 - 144#64) q 4 ∧ ParseHost p lib H cell kind v out)
    ⟨by region, copy_reads fun i lt => ?_, env⟩ fun m1 ⟨stores, copied, env⟩ => ?_
  · interval_cases i <;> (rv_fact; exact byte_back)
  have step1 := Since.changes (H := H) stores (by simpa using taken_part stack1 (by region))
  have text : Spells (r 2 - 144#64) (rest.take 4) m1 := (spells.take 4).copied copied (by simp)
  rw [← start] at spells
  refine inputSequenceStream site spot stackTaken headerTaken s long fit spells step1 text env
    (feed.since step1 (by simpa using by region) (by simpa using by region)) ?_
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ ?_ ?_ ?_ ?_ ?_ ?_ <;> try rv_fact

end BtcLean.Impl.ISA.RV64.Parse
