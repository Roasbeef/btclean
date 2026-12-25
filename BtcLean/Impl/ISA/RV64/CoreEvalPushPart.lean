import BtcLean.Impl.ISA.RV64.CoreEvalSaveSite

/-!
  # One inlined push on RV64

  The pushes of the stack opcodes differ in addresses, registers and the slot
  of the vector. The definitions here state each part for all sizes and all
  stacks, with the addresses as offsets in EvalScript.

  Checked claims:
  * `PushPart.code`: the parts push the vector in the slot.
  * `PushFew.ofTail`: the copy of a byte can be proved apart from the stores.
  * `BackSite.here`: the code after memmove can be the last part itself.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State DisjointRead readLE put_apply)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (saved)
open CoreSpend
open StackBlock (spots)

/-- There is room. The code clears the next header, stores the size of the
contents in the frame at `spill` and asks for a block. -/
def PushEnter (start ask : Nat) (slot spill : Word) (pre : Ends) (keep : List (Nat × Word)) :
    Prop :=
  ∀ ⦃p : Permissions⦄ ⦃E : EvalCall⦄ ⦃out ptr : Word⦄ ⦃n cap len : Nat⦄ ⦃u : State⦄,
    len ≤ 520 → Reach E start (pre u.mem E.vec ++ keep) u →
    Appending p E out cap n (E.sp + slot) ptr len u.mem →
    AppendRoom p E out cap n (E.sp + slot) → CheckedArrives p u fun t =>
      Changes ((placeAt out n, 24) :: spots E.sp [(120#64, 16)]) u.mem t.mem ∧
      Cells t.mem E.sp [(spill, 8, word len)] ∧ EvalHold E t.regs ∧
      Regs ((26, placeAt out n) :: keep) t.regs ∧
      if len = 0 then t.pc = evalEntry + BitVec.ofNat 64 ask + 2#64 ∧ t.regs 15 = 0
      else t.pc = (HeapService.new).base ∧ t.regs 1 = evalEntry + BitVec.ofNat 64 ask ∧
        t.regs 10 = word len

/-- The code writes the address of the block to the header and starts the
copy. The names `two` and `tiny` say what is in registers for a long and for a
short element. -/
def PushHold (ask copied small : Nat) (slot spill : Word) (keep : List (Nat × Word))
    (two : Word → Word → Nat → List (Nat × Word))
    (tiny : Word → Word → Nat → Word → List (Nat × Word)) : Prop :=
  ∀ ⦃p : Permissions⦄ ⦃E : EvalCall⦄ ⦃out ptr b : Word⦄ ⦃n cap len : Nat⦄ ⦃r : Nat → Word⦄
    ⦃m : Memory⦄, len ≤ 520 → Appending p E out cap n (E.sp + slot) ptr len m →
    AppendRoom p E out cap n (E.sp + slot) → Cells m E.sp [(spill, 8, word len)] → EvalHold E r →
    Regs ((26, placeAt out n) :: keep) r → r 15 = b →
    CheckedArrives p ⟨evalEntry + BitVec.ofNat 64 ask + 2#64, r, m⟩ fun t =>
      t.mem = placed m (placeAt out n) b len ∧ EvalHold E t.regs ∧
      if len ≤ 1 then t.pc = evalEntry + BitVec.ofNat 64 small ∧
        Regs (tiny (placeAt out n) ptr len b) t.regs
      else Regs (two (placeAt out n) ptr len) t.regs ∧ t.pc = (HeapService.move).base ∧
        t.regs 1 = evalEntry + BitVec.ofNat 64 copied ∧ t.regs 10 = b ∧ t.regs 11 = ptr ∧
        t.regs 12 = word len

/-- The code from `tail` stores the end of the contents and the new end of the
stack. The size of the contents is as in `when`. In the end `Fin` holds for the
block and the size of the vector. -/
def PushTail (tail : Nat) (slot : Word) (when : Nat → Prop)
    (ready : Word → Word → Nat → Word → List (Nat × Word))
    (Fin : EvalCall → Word → Nat → State → Prop) : Prop :=
  ∀ ⦃p : Permissions⦄ ⦃E : EvalCall⦄ ⦃out ptr b : Word⦄ ⦃n cap len : Nat⦄ ⦃t : State⦄, len ≤ 520 →
    when len → (len = 0 ↔ ptr = 0) → Appending p E out cap n (E.sp + slot) ptr len t.mem →
    AppendRoom p E out cap n (E.sp + slot) → Reach E tail (ready (placeAt out n) ptr len b) t →
    CheckedArrives p t fun v =>
      v.mem = pushed t.mem E.vec (placeAt out n) b len ∧ Fin E ptr len v

/-- The copy of at most one byte and the stores after it. -/
def PushFew (small : Nat) (slot : Word) (tiny : Word → Word → Nat → Word → List (Nat × Word))
    (Fin : EvalCall → Word → Nat → State → Prop) : Prop :=
  ∀ ⦃p : Permissions⦄ ⦃E : EvalCall⦄ ⦃out ptr b : Word⦄ ⦃n cap len : Nat⦄ ⦃r : Nat → Word⦄
    ⦃m : Memory⦄, len ≤ 1 → (len = 0 ↔ ptr = 0) →
    Appending p E out cap n (E.sp + slot) ptr len m →
    Appending p E out cap n (E.sp + slot) ptr len (copiedOne m b ptr len) →
    AppendRoom p E out cap n (E.sp + slot) → EvalHold E r →
    Regs (tiny (placeAt out n) ptr len b) r →
    (len = 1 → SingleByte p E (placeAt out n) (E.sp + slot) ptr b) →
    CheckedArrives p ⟨evalEntry + BitVec.ofNat 64 small, r, m⟩ fun t =>
      t.mem = pushed (copiedOne m b ptr len) E.vec (placeAt out n) b len ∧ Fin E ptr len t

/-- A full stack goes to the call that grows it. -/
def PushFull (start grew : Nat) (slot : Word) (pre : Ends) (keep : List (Nat × Word)) : Prop :=
  ∀ ⦃p : Permissions⦄ ⦃E : EvalCall⦄ ⦃out ptr : Word⦄ ⦃cap len : Nat⦄ ⦃u : State⦄,
    Reach E start (pre u.mem E.vec ++ keep) u →
    Appending p E out cap cap (E.sp + slot) ptr len u.mem →
    Room p 65776 1744 0 E.sp → Span p.readable E.vec 24 → E.vec.toNat % 8 = 0 →
    CheckedArrives p u fun t => Changes (spots E.sp [(120#64, 16)]) u.mem t.mem ∧
      EvalHold E t.regs ∧ Regs keep t.regs ∧
      t.pc = growEntry ∧ t.regs 1 = evalEntry + BitVec.ofNat 64 grew ∧ t.regs 10 = E.vec ∧
      t.regs 11 = placeAt out cap ∧ t.regs 12 = E.sp + slot

/-- The code after that call. -/
def PushAfter (grew : Nat) (slot : Word) (keep : List (Nat × Word))
    (Fin : EvalCall → Word → Nat → State → Prop) : Prop :=
  ∀ ⦃p : Permissions⦄ ⦃E : EvalCall⦄ ⦃out ptr : Word⦄ ⦃n cap len : Nat⦄ ⦃r : Nat → Word⦄
    ⦃m : Memory⦄, (len = 0 ↔ ptr = 0) → Appending p E out cap (n + 1) (E.sp + slot) ptr len m →
    Room p 65776 1744 0 E.sp → Span p.readable E.vec 24 → E.vec.toNat % 8 = 0 →
    EvalHold E r → Regs keep r →
    CheckedArrives p ⟨evalEntry + BitVec.ofNat 64 grew, r, m⟩ fun t => t.mem = m ∧ Fin E ptr len t

/-- The code from `start` pushes the vector in the slot. In the end `Fin` holds
for its block and its size. The other names are those of the parts. -/
def PushPart (start ask copied small grew : Nat) (slot spill : Word) (pre : Ends)
    (keep : List (Nat × Word)) (two : Word → Word → Nat → List (Nat × Word))
    (tiny : Word → Word → Nat → Word → List (Nat × Word))
    (Fin : EvalCall → Word → Nat → State → Prop) : Prop :=
  ∀ ⦃p : Permissions⦄ ⦃E : EvalCall⦄ ⦃out ptr : Word⦄ ⦃n cap len : Nat⦄ ⦃u : State⦄, len ≤ 520 →
    (len = 0 ↔ ptr = 0) → Room p 65776 1744 0 E.sp → Span p.readable E.vec 24 →
    E.vec.toNat % 8 = 0 → Reach E start (pre u.mem E.vec ++ keep) u →
    PushSite p E out cap n (E.sp + slot) ptr len u (evalEntry + BitVec.ofNat 64 ask)
      (evalEntry + BitVec.ofNat 64 copied) (evalEntry + BitVec.ofNat 64 small)
      (evalEntry + BitVec.ofNat 64 grew) [(120#64, 16)] [(spill, 8, word len)]
      ((26, placeAt out n) :: keep) (two (placeAt out n) ptr len) keep
      (tiny (placeAt out n) ptr len) (Fin E ptr len)

variable {slot spill : Word} {start ask copied small tail end_ grew : Nat} {pre : Ends}
  {keep : List (Nat × Word)} {two : Word → Word → Nat → List (Nat × Word)}
  {tiny ready last : Word → Word → Nat → Word → List (Nat × Word)}
  {Fin : EvalCall → Word → Nat → State → Prop} {one many : Nat → Prop}

/-- The copy of a byte can go on with the code for a long vector. -/
theorem PushFew.ofTail (byte : ∀ place, ByteSite small tail (tiny place) (ready place))
    (tailC : PushTail tail slot one ready Fin) (sizes : ∀ n, n ≤ 1 → one n) :
    PushFew small slot tiny Fin := by
  intro p E out ptr b n cap len r m few null at_ at1 ranges hold regs access
  obtain ⟨t, path, same, ready⟩ := byte _ (by omega) few r m b at_.linked hold regs fun one =>
    ⟨(access one).1, (access one).2.1⟩
  obtain ⟨v, more, memV, fin⟩ :=
    tailC (by omega) (sizes len few) null (same ▸ at1) ranges ready
  exact ⟨v, path.trans more, same ▸ memV, fin⟩

/-- The parts push a vector. -/
theorem PushPart.code (enter : PushEnter start ask slot spill pre keep)
    (taken : ∀ p, TakenCode p (evalEntry + BitVec.ofNat 64 ask))
    (hold : PushHold ask copied small slot spill keep two tiny)
    (few : PushFew small slot tiny Fin)
    (back : ∀ place, BackSite copied end_ (two place) (last place))
    (endC : PushTail end_ slot many last Fin) (sizes : ∀ n, 1 < n → many n)
    (full : PushFull start grew slot pre keep) (after : PushAfter grew slot keep Fin)
    (even : (evalEntry + BitVec.ofNat 64 ask).toNat % 2 = 0 ∧
      (evalEntry + BitVec.ofNat 64 copied).toNat % 2 = 0 ∧
      (evalEntry + BitVec.ofNat 64 grew).toNat % 2 = 0)
    (kept : (∀ v ∈ (26, 0) :: keep, v.1 ∈ saved) ∧ ∀ a b n, ∀ v ∈ two a b n, v.1 ∈ saved) :
    PushPart start ask copied small grew slot spill pre keep two tiny Fin := by
  intro p E out ptr n cap len u short null room readVec evenVec site
  refine PushSite.ofTail even (fun v mem => ?_) (fun at_ ranges => enter short site at_ ranges)
    (taken p) (fun r m b at_ ranges cells holdR regs block =>
      hold short at_ ranges cells holdR regs block)
    (fun less r m b at_ at1 ranges holdR regs access =>
      few less null at_ at1 ranges holdR regs access) (back _ (ptr := ptr) (len := len))
    (fun more t b at_ ranges ready => endC short (sizes len more) null at_ ranges ready)
    (fun eq at_ => ?_) fun r m out cap at_ holdR regs =>
      after null at_ room readVec evenVec holdR regs
  · rcases List.mem_append.mp mem with mem | mem
    · rcases List.mem_cons.mp mem with rfl | mem
      · exact kept.1 (26, 0) (by simp)
      · exact kept.1 v (by simp [mem])
    rcases List.mem_append.mp mem with mem | mem
    · exact kept.2 _ _ _ v mem
    · exact kept.1 v (by simp [mem])
  · subst eq
    exact full site at_ room readVec evenVec

/-- The release of the vector in the frame follows at `free`, or the code after
it at `next` if the vector is empty. X8 holds the block. -/
def Freeing (free next : Nat) (keep : List (Nat × Word)) (E : EvalCall) (ptr : Word) (len : Nat)
    (t : State) : Prop :=
  Reach E (if len = 0 then next else free) keep t ∧ (len ≠ 0 → t.regs 8 = ptr)

/-- The clearing of the header and the request. The arguments are the slice of
the code with the first offset in it, the slice for an empty vector and the
number of blocks before the request. -/
macro "push_enter " part:ident code:ident off:num stub:ident scode:ident steps:num : tactic =>
    `(tactic| (
  intro p E out ptr n cap len u short site at_ ranges
  obtain ⟨pc, r, m⟩ := u
  obtain ⟨⟨pcE, hold⟩, regs⟩ := site
  dsimp only at *
  subst pcE
  have last := at_.last
  have stop := at_.stop
  simp only [Regs, atEnd, atStop, List.cons_append, List.nil_append, List.forall_mem_cons, last,
    stop] at regs
  obtain ⟨r2, -, -, r9, -⟩ := hold.all
  have room := ranges.room
  have linked := at_.linked
  have source := at_.source
  have sourceEnd := at_.sourceEnd
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at sourceEnd
  have differ : (placeAt out n == out + word (24 * cap)) = false := by simpa using ranges.some
  have differ' : (out + word (24 * cap) == placeAt out n) = false := by
    simpa using ranges.some.symm
  have access := rowFields ranges.write ranges.even
  have W0 := access.1
  have W1 := access.2.1
  have W2 := access.2.2
  have v16 := field_access ranges.vecRead ranges.vecEven 16#64 8 (by decide) (by decide)
  have away : DisjointRead (placeAt out n) 24 (E.sp - BitVec.ofNat 64 65776) 67520 :=
    ranges.frame.symm.reads
  refine enterSlice $part $code $off linked rfl (by decide) fun code ex => ?_
  by_cases none : len = 0
  · have same : (ptr + word len == ptr) = true := by simp [none, word]
    rv_steps 6 code ex room [r2, r9, stop, regs, differ, differ', source, sourceEnd, same, bne,
      X86.StackReads.beyond away, X86.Counts.distance]
    refine enterSlice $stub $scode 0 (by still_linked linked room) rfl (by decide)
      fun code ex => ?_
    rv_steps 1 code ex room [r2]
    refine ⟨_, .refl, by rv_moves, List.forall_mem_singleton.mpr (by rv_norm [BitVec.add_zero]),
      hold.keep (by simp [evalKept, put_apply]), by simp [Regs, put_apply, regs], ?_⟩
    dsimp only
    rw [ite_eq_left none]
    exact ⟨by decide, rfl⟩
  · have same : (ptr + word len == ptr) = false := X86.Counts.differ ptr (by omega) (by omega)
    have plus := signedNonneg (n := len) (by omega)
    have minus := signedMinus (n := len) (by omega)
    rv_steps $steps code ex room [r2, r9, stop, regs, differ, differ', source, sourceEnd, same,
      bne, plus, minus, X86.StackReads.beyond away, X86.Counts.distance]
    refine ⟨_, .refl, by rv_moves, List.forall_mem_singleton.mpr (by rv_norm [BitVec.add_zero]),
      hold.keep (by simp [evalKept, put_apply]), by simp [Regs, put_apply, regs], ?_⟩
    dsimp only
    rw [ite_eq_right none]
    exact ⟨by decide, rfl, rfl⟩))

/-- The stores to the header and the start of the copy. The last two numbers
count the blocks after the stores for a short and for a long vector. -/
macro "rv_push_hold " part:ident code:ident off:num few:num more:num : tactic => `(tactic| (
  intro p E out ptr b n cap len r m short at_ ranges cells hold regs block
  simp only [Regs, List.forall_mem_cons] at regs
  have r2 := hold.all.1
  have room := ranges.room
  have source := at_.source
  have sourceEnd := at_.sourceEnd
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at sourceEnd
  have spilled := cells _ (List.mem_singleton_self _)
  dsimp only at spilled
  have access := rowFields ranges.write ranges.even
  have W0 := access.1
  have W1 := access.2.1
  have W2 := access.2.2
  have away : DisjointRead (placeAt out n) 24 (E.sp - BitVec.ofNat 64 65776) 67520 :=
    ranges.frame.symm.reads
  have over := signedOver (n := len) (k := 1) (by omega) (by decide)
  have upTo := signedUpTo (n := len) (k := 1) (by omega) (by decide)
  refine enterSlice $part $code $off at_.linked rfl (by decide) fun code ex => ?_
  rv_steps 3 code ex room [r2, regs, block, source, sourceEnd, spilled,
    X86.StackReads.beyond away, X86.StackReads.beyondTop away, X86.Counts.distance,
    BitVec.add_comm (word len) b]
  by_cases few : len ≤ 1
  · have no : (1 < len) = False := by simpa using few
    have yes : (len ≤ 1) = True := by simpa using few
    rv_steps $few code ex room [over, upTo, no, yes, r2, regs, block, X86.Counts.distance]
    refine ⟨_, .refl, by rv_norm [placed], hold.keep (by simp [evalKept, put_apply]), ?_⟩
    dsimp only
    try rw [ite_eq_left few]
    exact ⟨by decide, by simp [Regs, put_apply, regs, block]⟩
  · have yes : (1 < len) = True := by simpa using few
    have no : (len ≤ 1) = False := by simpa using few
    rv_steps $more code ex room [over, upTo, yes, no, r2, regs, block, X86.Counts.distance]
    refine ⟨_, .refl, by rv_norm [placed], hold.keep (by simp [evalKept, put_apply]), ?_⟩
    dsimp only
    try rw [ite_eq_right few]
    exact ⟨by simp [Regs, put_apply, regs], by decide, rfl, by simp [put_apply, block], rfl,
      rfl⟩))

/-- The last two stores of a push that goes on with the next one. -/
macro "push_tail " part:ident code:ident off:num stop:num : tactic => `(tactic| (
  intro p E out ptr b n cap len t short _ null at_ ranges ready
  obtain ⟨pc, r, m⟩ := t
  obtain ⟨⟨pcE, hold⟩, regs⟩ := ready
  dsimp only at *
  subst pcE
  simp only [Regs, List.forall_mem_cons] at regs
  obtain ⟨r2, -, -, r9, -⟩ := hold.all
  have last := at_.last
  have access := rowFields ranges.write ranges.even
  have W1 := access.2.1
  have v8 := field_access ranges.vecRead ranges.vecEven 8#64 8 (by decide) (by decide)
  have w8 := field_access ranges.vecWrite ranges.vecEven 8#64 8 (by decide) (by decide)
  refine enterSlice $part $code $off at_.linked rfl (by decide) fun code ex => ?_
  rv_steps 2 code ex ranges [r9, last, regs] $stop
  refine ⟨_, .refl, by rv_norm [pushed], ⟨by dsimp only; decide,
    hold.keep (by simp [evalKept, put_apply])⟩, ?_⟩
  simp [Regs, atEnd, put_apply, regs, X86.StackReads.eight]))

/-- The last two stores of the last push. The release of the vector follows. -/
macro "push_last " part:ident code:ident off:num stop:num : tactic => `(tactic| (
  intro p E out ptr b n cap len t short many null at_ ranges ready
  obtain ⟨pc, r, m⟩ := t
  obtain ⟨⟨pcE, hold⟩, regs⟩ := ready
  dsimp only at *
  subst pcE
  simp only [Regs, List.forall_mem_cons] at regs
  obtain ⟨r2, -, -, r9, -⟩ := hold.all
  have last := at_.last
  have access := rowFields ranges.write ranges.even
  have W1 := access.2.1
  have v8 := field_access ranges.vecRead ranges.vecEven 8#64 8 (by decide) (by decide)
  have w8 := field_access ranges.vecWrite ranges.vecEven 8#64 8 (by decide) (by decide)
  refine enterSlice $part $code $off at_.linked rfl (by decide) fun code ex => ?_
  rv_steps 2 code ex ranges [r9, last, regs] $stop
  refine ⟨_, .refl, by rv_norm [pushed], ⟨⟨?_, hold.keep (by simp [evalKept, put_apply])⟩, ?_⟩,
    fun _ => by simp [put_apply, regs]⟩
  · rw [ite_eq_right (by omega)]
    dsimp only
    decide
  · simp [Regs, put_apply, regs]))

/-- The last push of a vector of at most one byte. The slices are those of the
test for a single byte with the stores for an empty vector after it, of the
copy of the byte, and of the last store after this copy. The first number
counts the blocks for an empty vector. -/
macro "push_few " part:ident code:ident steps:num byte:ident bcode:ident body:ident mcode:ident
    off:num stop:num : tactic => `(tactic| (
  intro p E out ptr b n cap len r m few null at_ _ ranges hold regs access
  simp only [Regs, List.forall_mem_cons] at regs
  obtain ⟨r2, -, -, r9, -⟩ := hold.all
  have last := at_.last
  have linked := at_.linked
  have fields := rowFields ranges.write ranges.even
  have W1 := fields.2.1
  have v8 := field_access ranges.vecRead ranges.vecEven 8#64 8 (by decide) (by decide)
  have w8 := field_access ranges.vecWrite ranges.vecEven 8#64 8 (by decide) (by decide)
  have same := X86.Counts.same (n := len) (k := 1) (by omega) (by decide)
  refine enterSlice $part $code 0 linked rfl (by decide) fun code ex => ?_
  by_cases one : len = 1
  · subst one
    have access := access rfl
    have from_ := access.1
    have into := access.2.1
    have some : ptr ≠ 0 := fun eq => absurd (null.mpr eq) (by decide)
    rv_steps 1 code ex ranges [regs, show (word 1 == 1#64) = true by decide]
    refine enterSlice $byte $bcode 0 linked rfl (by decide) fun code ex => ?_
    rv_steps 3 code ex ranges [r9, last, regs]
    refine enterSlice $body $mcode $off (by still_linked linked ranges) rfl (by decide)
      fun code ex => ?_
    rv_steps 1 code ex ranges [r9] $stop
    refine ⟨_, .refl, by rv_norm [pushed, copiedOne, word], ⟨⟨?_,
      hold.keep (by simp [evalKept, put_apply])⟩, ?_⟩, fun _ => by simp [put_apply, regs]⟩
    · rw [ite_eq_right (by decide)]
      dsimp only
      decide
    · simp [Regs, put_apply, regs]
  · have no : (word len == 1#64) = false := same.trans (by simpa using one)
    have none : len = 0 := by omega
    subst none
    have zero : ptr = 0#64 := null.mp rfl
    subst zero
    rv_steps $steps code ex ranges [r9, last, regs, no, bne, beq_self_eq_true]
    refine ⟨_, .refl, by rv_norm [pushed, copiedOne, one, word], ⟨⟨?_,
      hold.keep (by simp [evalKept, put_apply])⟩, ?_⟩, fun some => absurd rfl some⟩
    · rw [ite_eq_left rfl]
      dsimp only
      decide
    · simp [Regs, put_apply, regs]))

/-- After the last push the code goes on without a further step. -/
theorem BackSite.here {two : Word → Nat → List (Nat × Word)} :
    BackSite copied copied two fun a n b => (10, b) :: two a n :=
  fun _ _ _ _ _ _ _ _ hold regs block =>
    ⟨_, .refl, rfl, ⟨rfl, hold⟩, List.forall_mem_cons.mpr ⟨block, regs⟩⟩

/-- The jump to the call that grows the stack. -/
macro "push_full " part:ident code:ident off:num full:ident fcode:ident steps:num : tactic =>
    `(tactic| (
  intro p E out ptr cap len u site at_ room readVec evenVec
  obtain ⟨pc, r, m⟩ := u
  obtain ⟨⟨pcE, hold⟩, regs⟩ := site
  dsimp only at *
  subst pcE
  have last := at_.last
  have stop : readLE m (E.vec + 16#64) 8 = placeAt out cap := at_.stop
  simp only [Regs, atEnd, atStop, List.cons_append, List.nil_append, List.forall_mem_cons, last,
    stop] at regs
  obtain ⟨r2, -, -, r9, -⟩ := hold.all
  have v16 := field_access readVec evenVec 16#64 8 (by decide) (by decide)
  refine enterSlice $part $code $off at_.linked rfl (by decide) fun code ex => ?_
  rv_steps 1 code ex room [r9, stop, regs, beq_self_eq_true]
  refine enterSlice $full $fcode 0 at_.linked rfl (by decide) fun code ex => ?_
  rv_steps $steps code ex room [r2, r9, regs]
  exact ⟨_, .refl, by rv_spots, hold.keep (by simp [evalKept, put_apply]),
    by simp [Regs, put_apply, regs], by dsimp only; decide, rfl, by simp [put_apply, r9],
    by simp [put_apply, regs], by simp [put_apply, r2]⟩))

/-- The end of the stack is read again after that call. -/
macro "push_after " part:ident code:ident off:num steps:num stop:num : tactic => `(tactic| (
  intro p E out ptr n cap len r m _ at_ room readVec evenVec hold regs
  simp only [Regs, List.forall_mem_cons] at regs
  obtain ⟨r2, -, -, r9, -⟩ := hold.all
  have v8 := field_access readVec evenVec 8#64 8 (by decide) (by decide)
  refine enterSlice $part $code $off at_.linked rfl (by decide) fun code ex => ?_
  rv_steps $steps code ex room [r9] $stop
  exact ⟨_, .refl, rfl, ⟨by dsimp only; decide, hold.keep (by simp [evalKept, put_apply])⟩,
    by simp [Regs, atEnd, put_apply, regs]⟩))

/-- The last push reads the block of the vector after that call. -/
macro "push_after_last " part:ident code:ident off:num : tactic => `(tactic| (
  intro p E out ptr n cap len r m null at_ room readVec evenVec hold regs
  simp only [Regs, List.forall_mem_cons] at regs
  have r2 := hold.all.1
  have source := at_.source
  refine enterSlice $part $code $off at_.linked rfl (by decide) fun code ex => ?_
  by_cases none : len = 0
  · have zero : ptr = 0#64 := null.mp none
    subst zero
    rv_steps 1 code ex room [r2, source, beq_self_eq_true]
    refine ⟨_, .refl, rfl, ⟨⟨?_, hold.keep (by simp [evalKept, put_apply])⟩,
      by simp [Regs, put_apply, regs]⟩, fun some => absurd none some⟩
    rw [ite_eq_left none]
    dsimp only
    decide
  · have full : (ptr == 0#64) = false := by simpa using fun eq => none (null.mpr eq)
    rv_steps 2 code ex room [r2, source, full]
    refine ⟨_, .refl, rfl, ⟨⟨?_, hold.keep (by simp [evalKept, put_apply])⟩,
      by simp [Regs, put_apply, regs]⟩, fun _ => by simp [put_apply]⟩
    rw [ite_eq_right none]
    dsimp only
    decide))

end BtcLean.Impl.ISA.RV64.CoreEval
