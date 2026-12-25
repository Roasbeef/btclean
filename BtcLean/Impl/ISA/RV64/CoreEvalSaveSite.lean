import BtcLean.Impl.ISA.RV64.CoreEvalMoveSteps
import BtcLean.Impl.ISA.RV64.CoreEvalReach
import BtcLean.Impl.ISA.StoreSwap

/-!
  # One use of the inlined copy constructor on RV64

  Each use has five parts before the end of the contents is stored. The uses
  differ in addresses, registers and the slot. The definitions here state each
  part for all elements and all sizes, with the addresses as offsets in
  EvalScript.

  Checked claims:
  * `SaveSite.code` and `SaveSite.same`: the parts copy an element to the
    frame.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put_apply)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (saved)
open CoreSpend
open StackBlock (spots)

/-- The registers that hold the end of the stack and the end of its block. -/
abbrev Ends := Memory → Word → List (Nat × Word)

/-- X26 holds the end of the stack. -/
def atEnd : Ends := fun m vec => [(26, readLE m (vec + 8#64) 8)]

/-- The end of the block is in the register `j`. -/
def atStop (j : Nat) : Ends := fun m vec =>
  [(26, readLE m (vec + 8#64) 8), (j, readLE m (vec + 16#64) 8)]

/-- The test at `enter` finds enough elements, and X8 gets the address of the
header that is `need` places below the end of the stack. -/
def CopyStart (enter start need : Nat) : Prop :=
  ∀ ⦃p : Permissions⦄ ⦃E : EvalCall⦄ ⦃out : Word⦄ ⦃count total cap : Nat⦄ ⦃u : State⦄,
    total = count + need → Body p u.mem E out total cap →
    EvalSite E (evalEntry + BitVec.ofNat 64 enter) u → CheckedArrives p u fun t =>
      t.mem = u.mem ∧ Reach E start [(8, out + word (24 * count)), (20, third)] t

/-- X8 holds the address of the header. The code clears the vector in the slot,
computes the size in the register `size` and asks for a block. The registers
`keep` are not used. The address of the block is in the register `held`. -/
def SaveEnter (start ask size : Nat) (slot : Word) (keep : List (Nat × Word))
    (held : Nat := 15) : Prop :=
  ∀ ⦃p : Permissions⦄ ⦃E : EvalCall⦄ ⦃out src ptr : Word⦄ ⦃count total cap len : Nat⦄ ⦃u : State⦄,
    src = out + word (24 * count) → count < total → len ≤ 520 → Reach E start ((8, src) :: keep) u →
    Body p u.mem E out total cap → readLE u.mem src 8 = ptr →
    readLE u.mem (src + 8#64) 8 = ptr + word len → CheckedArrives p u fun t =>
      Changes [(E.sp + slot, 24)] u.mem t.mem ∧ EvalHold E t.regs ∧
      Regs ((8, src) :: (size, word len) :: keep) t.regs ∧
      if len = 0 then t.pc = evalEntry + BitVec.ofNat 64 ask + 2#64 ∧ t.regs held = 0
      else t.pc = (HeapService.new).base ∧ t.regs 1 = evalEntry + BitVec.ofNat 64 ask ∧
        t.regs 10 = word len

/-- The code writes the address of the block to the vector and starts the copy.
The names `two` and `tiny` say what is in registers for a long and for a short
element. -/
def SaveHold (ask copied small size : Nat) (slot : Word) (keep : List (Nat × Word))
    (two : Nat → List (Nat × Word)) (tiny : Word → Nat → Word → List (Nat × Word))
    (held : Nat := 15) : Prop :=
  ∀ ⦃p : Permissions⦄ ⦃E : EvalCall⦄ ⦃out src ptr b : Word⦄ ⦃count total cap len : Nat⦄
    ⦃r : Nat → Word⦄ ⦃m : Memory⦄,
    src = out + word (24 * count) → count < total → len ≤ 520 → Body p m E out total cap →
    readLE m src 8 = ptr → readLE m (src + 8#64) 8 = ptr + word len → EvalHold E r →
    Regs ((8, src) :: (size, word len) :: keep) r → r held = b →
    CheckedArrives p ⟨evalEntry + BitVec.ofNat 64 ask + 2#64, r, m⟩ fun t =>
      t.mem = headed m (E.sp + slot) b len ∧ EvalHold E t.regs ∧
      if len ≤ 1 then t.pc = evalEntry + BitVec.ofNat 64 small ∧ Regs (tiny ptr len b) t.regs
      else Regs (two len) t.regs ∧ t.pc = (HeapService.move).base ∧
        t.regs 1 = evalEntry + BitVec.ofNat 64 copied ∧ t.regs 10 = b ∧ t.regs 11 = ptr ∧
        t.regs 12 = word len

/-- The copy of at most one byte. It goes on at `tail` with the registers
`ready`. -/
def ByteSite (small tail : Nat) (tiny : Word → Nat → Word → List (Nat × Word))
    (ready : Word → Nat → Word → List (Nat × Word)) : Prop :=
  ∀ ⦃p : Permissions⦄ ⦃E : EvalCall⦄ ⦃ptr : Word⦄ ⦃len : Nat⦄, len ≤ 520 →
    ByteCode p E (evalEntry + BitVec.ofNat 64 small) ptr len (tiny ptr len)
      (fun b => Reach E tail (ready ptr len b))

/-- The step after memmove goes on there as well. -/
def BackSite (copied tail : Nat) (two : Word → Nat → List (Nat × Word))
    (ready : Word → Nat → Word → List (Nat × Word)) : Prop :=
  ∀ ⦃p : Permissions⦄ ⦃E : EvalCall⦄ ⦃ptr : Word⦄ ⦃len : Nat⦄,
    BackCode p E (evalEntry + BitVec.ofNat 64 copied) (two ptr len)
      (fun b => Reach E tail (ready ptr len b))

/-- The code from `tail` stores the end of the contents of an element with a
size as in `when`. The element is `below` places below the end of the stack. In
the end `Fin` holds. -/
def SaveTail (tail below : Nat) (slot : Word) (when : Nat → Prop)
    (ready : Word → Nat → Word → List (Nat × Word))
    (Fin : EvalCall → Word → Nat → State → Prop) : Prop :=
  ∀ ⦃p : Permissions⦄ ⦃E : EvalCall⦄ ⦃out src ptr b : Word⦄ ⦃count total cap len : Nat⦄ ⦃t : State⦄,
    src = out + word (24 * count) → total = count + below → len ≤ 520 → when len →
    Body p t.mem E out total cap → Reach E tail (ready ptr len b) t → CheckedArrives p t fun v =>
      v.mem = storeLE 8 t.mem (E.sp + slot + 8#64) (b + word len) ∧ Fin E src len v

/-- The code from `start` copies the element that is `below` places below the
end of the stack to the slot. In the end `Fin` holds. The other names are those
of the parts. -/
def SavePart (start ask copied small size below : Nat) (slot : Word) (keep : List (Nat × Word))
    (two : Nat → List (Nat × Word)) (tiny : Word → Nat → Word → List (Nat × Word))
    (Fin : EvalCall → Word → Nat → State → Prop) : Prop :=
  ∀ ⦃p : Permissions⦄ ⦃E : EvalCall⦄ ⦃out src ptr : Word⦄ ⦃count total cap len : Nat⦄ ⦃u : State⦄,
    src = out + word (24 * count) → total = count + below → len ≤ 520 →
    Reach E start ((8, src) :: keep) u →
    SaveCode p E out total cap src slot ptr len u (evalEntry + BitVec.ofNat 64 ask)
      (evalEntry + BitVec.ofNat 64 copied) (evalEntry + BitVec.ofNat 64 small)
      ((8, src) :: (size, word len) :: keep) (two len) (tiny ptr len) (Fin E src len)

variable {slot : Word} {start ask copied small tail end_ below size : Nat}
  {keep : List (Nat × Word)} {two : Nat → List (Nat × Word)}
  {tiny ready last : Word → Nat → Word → List (Nat × Word)}
  {Fin : EvalCall → Word → Nat → State → Prop} {one many : Nat → Prop}

/-- The parts copy an element. -/
theorem SaveSite.code (enter : SaveEnter start ask size slot keep)
    (taken : ∀ p, TakenCode p (evalEntry + BitVec.ofNat 64 ask))
    (hold : SaveHold ask copied small size slot keep two tiny)
    (byte : ByteSite small tail tiny ready) (back : BackSite copied end_ (fun _ => two) last)
    (tailC : SaveTail tail below slot one ready Fin) (endC : SaveTail end_ below slot many last Fin)
    (sizes : ∀ n, (n ≤ 1 → one n) ∧ (1 < n → many n))
    (even : (evalEntry + BitVec.ofNat 64 ask).toNat % 2 = 0 ∧
      (evalEntry + BitVec.ofNat 64 copied).toNat % 2 = 0) (pos : 0 < below)
    (kept : (∀ v ∈ (8, 0) :: (size, 0) :: keep, v.1 ∈ saved) ∧ ∀ n, ∀ v ∈ two n, v.1 ∈ saved) :
    SavePart start ask copied small size below slot keep two tiny Fin := by
  intro p E out src ptr count total cap len u at_ count_ short site
  have lt : count < total := by omega
  refine SaveCode.ofTail even (fun v mem => ?_)
    (fun body begin_ end_ => enter at_ lt short site body begin_ end_) (taken p)
    (fun r m b body begin_ end_ holdR regs block =>
      hold at_ lt short body begin_ end_ holdR regs block) (byte short)
    (back (ptr := ptr) (len := len))
    (fun few t b body ready => tailC at_ count_ short ((sizes len).1 few) body ready)
    fun more t b body ready => endC at_ count_ short ((sizes len).2 more) body ready
  rcases List.mem_append.mp mem with mem | mem
  · rcases List.mem_cons.mp mem with rfl | mem
    · exact kept.1 (8, 0) (by simp)
    rcases List.mem_cons.mp mem with rfl | mem
    · exact kept.1 (size, 0) (by simp)
    · exact kept.1 v (by simp [mem])
  · exact kept.2 len v mem

/-- The end of the contents is stored by the same code for all sizes. -/
theorem SaveSite.same (enter : SaveEnter start ask size slot keep)
    (taken : ∀ p, TakenCode p (evalEntry + BitVec.ofNat 64 ask))
    (hold : SaveHold ask copied small size slot keep two tiny)
    (byte : ByteSite small tail tiny ready) (back : BackSite copied tail (fun _ => two) ready)
    (tailC : SaveTail tail below slot (fun _ => True) ready Fin)
    (even : (evalEntry + BitVec.ofNat 64 ask).toNat % 2 = 0 ∧
      (evalEntry + BitVec.ofNat 64 copied).toNat % 2 = 0) (pos : 0 < below)
    (kept : (∀ v ∈ (8, 0) :: (size, 0) :: keep, v.1 ∈ saved) ∧ ∀ n, ∀ v ∈ two n, v.1 ∈ saved) :
    SavePart start ask copied small size below slot keep two tiny Fin :=
  SaveSite.code enter taken hold byte back tailC tailC
    (fun _ => ⟨fun _ => trivial, fun _ => trivial⟩) even pos kept

/-- The compiler may store the end of the block before the start of the
contents. -/
theorem headed_order {m : Memory} {sp i j k x y z : Word} (away : SlotsApart (j, 8) (i, 8)) :
    storeLE 8 (storeLE 8 (storeLE 8 m (sp + i) x) (sp + j) y) (sp + k) z =
      storeLE 8 (storeLE 8 (storeLE 8 m (sp + j) y) (sp + i) x) (sp + k) z := by
  rw [store_swap away.spots]

/-- The clearing of the vector and the request. The arguments are the slice of
the code with the first offset in it, the slice for an empty element, the slot
and the number of blocks before that slice. -/
macro "save_enter " part:ident code:ident off:num stub:ident scode:ident slot:num steps:num :
    tactic => `(tactic| (
  intro p E out src ptr count total cap len u at_ lt short site body begin_ end_
  obtain ⟨pc, r, m⟩ := u
  obtain ⟨⟨pcE, hold⟩, regs⟩ := site
  dsimp only at *
  subst pcE
  simp only [Regs, List.forall_mem_cons] at regs
  have r2 := hold.all.1
  have room := body.room
  have linked := body.linked
  have fits := body.fits
  have access := rowFields (at_ ▸ body.read count 1 (by decide) (by omega))
    (at_ ▸ body.even count)
  have R0 := access.1
  have R1 := access.2.1
  refine enterSlice $part $code $off linked rfl (by decide) fun code ex => ?_
  by_cases none : len = 0
  · have same : (ptr + word len == ptr) = true := by simp [none, word]
    rv_steps $steps code ex room [r2, regs, begin_, end_, same, bne]
    refine enterSlice $stub $scode 0 (by still_linked linked room) rfl (by decide)
      fun code ex => ?_
    rv_steps 1 code ex room [r2]
    refine ⟨_, .refl, show Changes (spots E.sp [(BitVec.ofNat 64 $slot, 24)]) _ _ by rv_spots,
      hold.keep (by simp [evalKept, put_apply]), by simp [Regs, put_apply, regs, none, word], ?_⟩
    dsimp only
    rw [ite_eq_left none]
    exact ⟨by decide, rfl⟩
  · have same : (ptr + word len == ptr) = false := X86.Counts.differ ptr (by omega) (by omega)
    have plus := signedNonneg (n := len) (by omega)
    have minus := signedMinus (n := len) (by omega)
    rv_steps 6 code ex room [r2, regs, begin_, end_, same, bne, plus, minus, X86.Counts.distance]
    refine ⟨_, .refl, show Changes (spots E.sp [(BitVec.ofNat 64 $slot, 24)]) _ _ by rv_spots,
      hold.keep (by simp [evalKept, put_apply]), by simp [Regs, put_apply, regs], ?_⟩
    dsimp only
    rw [ite_eq_right none]
    exact ⟨by decide, rfl, rfl⟩))

/-- The step after the request. -/
macro "copy_taken " part:ident code:ident off:num stop:num : tactic => `(tactic| (
  intro p r m linked
  refine enterSlice $part $code $off linked rfl (by decide) fun code ex => ?_
  rv_steps 1 code ex linked [] $stop
  exact ⟨_, .refl, rfl⟩))

/-- The stores to the vector and the start of the copy. The last two numbers
count the blocks after the stores for a short and for a long element. -/
macro "rv_save_hold " part:ident code:ident off:num few:num more:num : tactic => `(tactic| (
  intro p E out src ptr b count total cap len r m at_ lt short body begin_ end_ hold regs block
  simp only [Regs, List.forall_mem_cons] at regs
  have r2 := hold.all.1
  have room := body.room
  have fits := body.fits
  have access := rowFields (at_ ▸ body.read count 1 (by decide) (by omega))
    (at_ ▸ body.even count)
  have R0 := access.1
  have R1 := access.2.1
  have away := at_ ▸ body.away count 1 (by decide) (by omega)
  have over := signedOver (n := len) (k := 1) (by omega) (by decide)
  have upTo := signedUpTo (n := len) (k := 1) (by omega) (by decide)
  refine enterSlice $part $code $off body.linked rfl (by decide) fun code ex => ?_
  rv_steps 3 code ex room [r2, regs, block, begin_, end_, foreignField away,
    foreignFirst away, X86.Counts.distance, BitVec.add_comm (word len) b]
  by_cases few : len ≤ 1
  · have no : (1 < len) = False := by simpa using few
    have yes : (len ≤ 1) = True := by simpa using few
    rv_steps $few code ex room [over, upTo, no, yes, r2, regs, block, begin_, end_,
      foreignField away, foreignFirst away, X86.Counts.distance]
    refine ⟨_, .refl, by
      rv_norm [headed] <;> exact headed_order (by decide),
      hold.keep (by simp [evalKept, put_apply]), ?_⟩
    dsimp only
    try rw [ite_eq_left few]
    exact ⟨by decide, by simp [Regs, put_apply, regs, block]⟩
  · have yes : (1 < len) = True := by simpa using few
    have no : (len ≤ 1) = False := by simpa using few
    rv_steps $more code ex room [over, upTo, yes, no, r2, regs, block, begin_, end_,
      foreignField away, foreignFirst away, X86.Counts.distance]
    refine ⟨_, .refl, by
      rv_norm [headed] <;> exact headed_order (by decide),
      hold.keep (by simp [evalKept, put_apply]), ?_⟩
    dsimp only
    try rw [ite_eq_right few]
    exact ⟨by simp [Regs, put_apply, regs], by decide, rfl, by simp [put_apply, block], rfl,
      rfl⟩))

/-- The copy of at most one byte. The number counts the blocks for an empty
element. -/
macro "copy_byte " part:ident code:ident none:num : tactic => `(tactic| (
  intro p E ptr len short few r m b linked hold regs access
  simp only [Regs, List.forall_mem_cons] at regs
  have same := X86.Counts.same (n := len) (k := 1) (by omega) (by decide)
  refine enterSlice $part $code 0 linked rfl (by decide) fun code ex => ?_
  by_cases one : len = 1
  · subst one
    have access := access rfl
    have from_ := access.1
    have into := access.2
    rv_steps 3 code ex linked [regs, bne, show (word 1 == 1#64) = true by decide]
    exact ⟨_, .refl, by simp [copiedOne], ⟨by dsimp only; decide,
      hold.keep (by simp [evalKept, put_apply])⟩, by simp [Regs, put_apply, regs]⟩
  · have no : (word len == 1#64) = false := same.trans (by simpa using one)
    rv_steps $none code ex linked [regs, bne, no]
    exact ⟨_, .refl, by simp [copiedOne, one], ⟨by dsimp only; decide,
      hold.keep (by simp [evalKept, put_apply])⟩, by simp [Regs, put_apply, regs]⟩))

/-- The end of the contents is stored, and X8 gets the address of the last
element. The first number is the distance of the element before it from the
end of the stack. -/
macro "copy_last " below:num part:ident code:ident off:num stop:num : tactic => `(tactic| (
  intro p E out src ptr b count total cap len t at_ size short _ body ready
  subst size
  obtain ⟨pc, r, m⟩ := t
  obtain ⟨⟨pcE, hold⟩, regs⟩ := ready
  dsimp only at *
  subst pcE
  simp only [Regs, List.forall_mem_cons] at regs
  obtain ⟨r2, -, -, r9, -⟩ := hold.all
  have room := body.room
  have first := body.first
  have last := body.last
  have fits := body.fits
  have small := body.small
  have v8 := field_access body.readVec body.evenVec 8#64 8 (by decide) (by decide)
  have v0 := first_access body.readVec body.evenVec 8 (by decide) (by decide)
  have front := fromFront $below at_
  have differ := X86.Counts.differ out (n := 24 * (count + $below)) (by omega) (by omega)
  simp only [Nat.reduceMul] at front
  refine enterSlice $part $code $off body.linked rfl (by decide) fun code ex => ?_
  rv_steps 2 code ex room [r2, r9, first, last, regs, bne, differ, X86.Counts.span,
    X86.Counts.distance]
  rv_steps 1 code ex room [r2] $stop
  exact ⟨_, .refl, by rv_norm [BitVec.add_zero], ⟨by dsimp only; decide,
    hold.keep (by simp [evalKept, put_apply])⟩, by simp [Regs, put_apply, regs, front]⟩))

/-- The end of the contents is stored, and X8 gets the address of the next
element after a test of its index. The numbers are the distances of the two
elements from the end of the stack. The second slice is entered after the
test. -/
macro "copy_next " below:num need:num part:ident code:ident off:num body:ident bcode:ident
    stop:num : tactic => `(tactic| (
  intro p E out src ptr b count total cap len t at_ size short _ body ready
  subst size
  obtain ⟨pc, r, m⟩ := t
  obtain ⟨⟨pcE, hold⟩, regs⟩ := ready
  dsimp only at *
  subst pcE
  simp only [Regs, List.forall_mem_cons] at regs
  obtain ⟨r2, -, -, r9, -⟩ := hold.all
  have room := body.room
  have first := body.first
  have last := body.last
  have fits := body.fits
  have small := body.small
  have v8 := field_access body.readVec body.evenVec 8#64 8 (by decide) (by decide)
  have v0 := first_access body.readVec body.evenVec 8 (by decide) (by decide)
  have front := fromFront $below at_
  have found := indexInside (count := count + $below) (j := $need) (by omega) (by decide)
    (by omega)
  have elements := elementCount (count := count + $below) (by omega)
  have linked := body.linked
  simp only [Nat.reduceMul, Nat.reducePow, Nat.reduceSub] at front found
  refine enterSlice $part $code $off body.linked rfl (by decide) fun code ex => ?_
  rv_steps 2 code ex room [r2, r9, first, last, regs, elements, found, X86.Counts.span,
    X86.Counts.distance]
  refine enterSlice $body $bcode 0 (by still_linked linked room) rfl (by decide)
    fun code ex => ?_
  rv_steps 1 code ex room [r2] $stop
  exact ⟨_, .refl, by rv_norm [BitVec.add_zero], ⟨by dsimp only; decide,
    hold.keep (by simp [evalKept, put_apply])⟩, by simp [Regs, put_apply, regs, front]⟩))

/-- The end of the contents is stored, and the end of the stack and the end of
its block are read. -/
macro "copy_ends " part:ident code:ident off:num stop:num : tactic => `(tactic| (
  intro p E out src ptr b count total cap len t _ _ _ _ body ready
  obtain ⟨pc, r, m⟩ := t
  obtain ⟨⟨pcE, hold⟩, regs⟩ := ready
  dsimp only at *
  subst pcE
  simp only [Regs, List.forall_mem_cons] at regs
  obtain ⟨r2, -, -, r9, -⟩ := hold.all
  have room := body.room
  have last := body.last
  have stop := body.stop
  have away := body.awayVec
  have v8 := field_access body.readVec body.evenVec 8#64 8 (by decide) (by decide)
  have v16 := field_access body.readVec body.evenVec 16#64 8 (by decide) (by decide)
  refine enterSlice $part $code $off body.linked rfl (by decide) fun code ex => ?_
  rv_steps 1 code ex room [r2, r9, last, stop, regs] $stop
  exact ⟨_, .refl, by rv_norm [BitVec.add_zero], ⟨by dsimp only; decide,
    hold.keep (by simp [evalKept, put_apply])⟩, by
      simp (disch := decide) [Regs, atEnd, atStop, put_apply, regs, foreignField away, last,
        stop]⟩))

/-- The start of an opcode that copies elements. The first number is the
distance of the element from the end of the stack, the second is the largest
size of a stack that is too small. The slices are those of the test, with the
distance to the constant for the number of headers, and of the copies, with the
offset where the address is known. -/
macro "start_code " need:num few:num part:ident code:ident far:num body:ident bcode:ident
    stop:num : tactic => `(tactic| (
  intro p E out count total cap u size b site
  obtain ⟨pc, r, m⟩ := u
  obtain ⟨pcE, hold⟩ := site
  dsimp only at *
  subst pcE size
  obtain ⟨r2, -, -, r9, -⟩ := hold.all
  have fits := b.fits
  have small := b.small
  have room := b.room
  have first := b.first
  have last := b.last
  have ratio := b.ratio
  have ratioRead := b.ratioRead
  have v8 := field_access b.readVec b.evenVec 8#64 8 (by decide) (by decide)
  have v0 := first_access b.readVec b.evenVec 8 (by decide) (by decide)
  have test := manyBytes (count := count + $need) (k := $few) (by omega) (by omega)
  have found := indexInside (count := count + $need) (j := $need) (by omega) (by decide) (by omega)
  have elements := elementCount (count := count + $need) (by omega)
  have front := fromFront (head := out + word (24 * count)) $need rfl
  have third_ : Slice.base $part + BitVec.ofNat 64 $far = thirdAt := by decide
  simp only [Nat.reduceMul, Nat.reducePow, Nat.reduceSub, BitVec.reduceToNat, BitVec.reduceOfNat]
    at test found front third_
  refine enterSlice $part $code 0 b.linked rfl (by decide) fun code ex => ?_
  rv_steps 2 code ex room [r2, r9, first, last, third_, ratio, X86.Counts.span,
    X86.Counts.distance, test, elements, found]
  refine enterSlice $body $bcode 0 b.linked rfl (by decide) fun code ex => ?_
  rv_steps 1 code ex room [r2] $stop
  exact ⟨_, .refl, rfl, ⟨by dsimp only; decide, hold.keep (by simp [evalKept, put_apply])⟩, by
    simp [Regs, put_apply, front]⟩))

/-- The step after memmove. -/
macro "copy_back " part:ident code:ident off:num stop:num : tactic => `(tactic| (
  intro p E ptr len r m b linked hold regs block
  simp only [Regs, List.forall_mem_cons] at regs
  refine enterSlice $part $code $off linked rfl (by decide) fun code ex => ?_
  rv_steps 1 code ex linked [block] $stop
  exact ⟨_, .refl, rfl, ⟨by dsimp only; decide, hold.keep (by simp [evalKept, put_apply])⟩,
    by simp [Regs, put_apply, regs, block]⟩))

end BtcLean.Impl.ISA.RV64.CoreEval
