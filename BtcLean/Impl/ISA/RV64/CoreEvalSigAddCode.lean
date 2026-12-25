import BtcLean.Impl.ISA.RV64.CoreEvalCheckCode
import BtcLean.Impl.ISA.RV64.CoreEvalDropCode
import BtcLean.Impl.ISA.RV64.CoreEvalNumberPush

/-!
  # The code of OP_CHECKSIGADD in a tapscript on RV64

  In a tapscript the handler at the offset 2572 needs three elements. It
  reads the middle one as a number of at most four bytes into the slot 288
  of the frame, calls EvalChecksig with the signature and the key, removes
  the three elements and pushes the sum of the number and the answer of the
  call.

  Checked claims:
  * `sigAddShort`: with fewer than three elements the handler stores the
    status 17 and goes to the common exit.
  * `sigAddEnter`: with three elements it calls the constructor of
    CScriptNum on the middle one.
  * `sigAddCall`: behind the constructor it calls EvalChecksig with the
    signature, the key and the execution data.
  * `sigAddReturned`, `sigAddPop`: a call that failed leaves the loop. A
    call that returned removes the three elements with popstack.
  * `sigAddSerialize`: the sum goes to CScriptNum::serialize and onto the
    stack. Then the code counts the elements.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put_apply)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (saved)
open CoreSpend
open StackBlock (spots)

set_option maxRecDepth 65536

private def enterRaw := isa_region coreRV64EvalScript 2572 52
private def readRaw := isa_region coreRV64EvalScript 5646 24
private def callRaw := isa_region coreRV64EvalScript 5670 54
private def afterRaw := isa_region coreRV64EvalScript 5724 74
private def shortRaw := isa_region coreRV64EvalScript 13802 20
private def failRaw := isa_region coreRV64EvalScript 13794 8

private def enterCode := enterRaw.val
private def readCode := readRaw.val
private def callCode := callRaw.val
private def afterCode := afterRaw.val
private def shortCode := shortRaw.val
private def failCode := failRaw.val

private def headSlice : Slice := ⟨2572, enterCode, by decide +kernel, _, by decide +kernel,
  enterRaw.property⟩
private def readSlice : Slice := ⟨5646, readCode, by decide +kernel, _, by decide +kernel,
  readRaw.property⟩
private def callSlice : Slice := ⟨5670, callCode, by decide +kernel, _, by decide +kernel,
  callRaw.property⟩
private def afterSlice : Slice := ⟨5724, afterCode, by decide +kernel, _, by decide +kernel,
  afterRaw.property⟩
private def shortSlice : Slice := ⟨13802, shortCode, by decide +kernel, _, by decide +kernel,
  shortRaw.property⟩
private def failSlice : Slice := ⟨13794, failCode, by decide +kernel, _, by decide +kernel,
  failRaw.property⟩

/-- The slots that the code writes before the call of EvalChecksig: two
arguments and the result byte. -/
def sigAddSlots : List (Word × Nat) := [(0#64, 16), (203#64, 1)]

variable {p : Permissions} {m : Memory} {E : EvalCall} {out head b x err altHi altLo : Word}
  {r : Nat → Word} {count : Nat}

/-- The constant of the division by three is next to the handler. -/
private theorem enterThird : headSlice.base + 2796140#64 = thirdAt := by decide

/-- The facts of the size of a stack with three elements above `count`. -/
private theorem three_operands (small : count ≤ 2045) :
    (word (24 * (count + 3))).sshiftRight 3 * third = word (count + 3) ∧
      48 < (word (24 * (count + 3))).toNat ∧
      (word (count + 3) + 18446744073709551613#64).toNat < (word (count + 3)).toNat := by
  refine ⟨?_, ?_, ?_⟩
  · have := Eval.count 0#64 (n := count + 3) (by omega)
    rwa [X86.Counts.span] at this
  · rw [X86.Counts.value (by omega)]
    omega
  · have value : (word (count + 3)).toNat = count + 3 := X86.Counts.value (by omega)
    rw [BitVec.toNat_add, value]
    simp
    omega

/-- The handler in a tapscript with fewer than three elements. -/
theorem sigAddShort (linked : Linked p m) (room : Room p 65776 1744 0 E.sp)
    (hold : EvalHold E r) (tap : E.version = 3#64) (read : Span p.readable E.vec 24)
    (even : E.vec.toNat % 8 = 0) (start : readLE m E.vec 8 = out)
    (stop : readLE m (E.vec + 8#64) 8 = out + word (24 * count)) (few : count ≤ 2)
    (ratio : readLE m thirdAt 8 = third) (ratioRead : DataAccess p.readable thirdAt 8)
    (first : readLE m (E.sp + 336#64) 8 = altLo) (last : readLE m (E.sp + 344#64) 8 = altHi)
    (some : E.err ≠ 0) (write : DataAccess p.writable E.err 4) :
    CheckedArrives p ⟨evalEntry + 2572, r, m⟩
      (FailedAt r altHi altLo (storeLE 4 m E.err 17)) := by
  obtain ⟨r2, r3, r4, r9, r18, r19, r21, r22, -⟩ := hold.all
  have v8 := field_access read even 8#64 8 (by decide) (by decide)
  have v0 := first_access read even 8 (by decide) (by decide)
  have null : (E.err == 0#64) = false := by simpa using some
  have test : ¬48 < (word (24 * count)).toNat := by
    rw [X86.Counts.value (by omega)]
    omega
  have version : 1 < (r 22).toNat := by rw [r22, tap]; decide
  refine enterSlice headSlice enterCode 0 linked rfl (by decide) fun code ex => ?_
  rv_steps 1 code ex room [version, decide_true]
  rv_steps 2 code ex room [r9, start, stop, enterThird, ratio, X86.Counts.distance, test]
  refine enterSlice shortSlice shortCode 0 linked rfl (by decide) fun code ex => ?_
  rv_steps 3 code ex room [r2, r19, first, last, null, bne]
  exact ⟨_, .refl, by dsimp only; decide, by simp [put_apply], rfl, rfl, rfl, rfl⟩

/-- With three elements the handler reads the middle one as a number of at
most four bytes. `head` is the header of the signature. -/
theorem sigAddEnter (linked : Linked p m) (room : Room p 65776 1744 0 E.sp)
    (hold : EvalHold E r) (tap : E.version = 3#64) (read : Span p.readable E.vec 24)
    (even : E.vec.toNat % 8 = 0) (start : readLE m E.vec 8 = out)
    (stop : readLE m (E.vec + 8#64) 8 = out + word (24 * (count + 3)))
    (at_ : head = out + word (24 * count)) (small : count ≤ 2045)
    (ratio : readLE m thirdAt 8 = third) (ratioRead : DataAccess p.readable thirdAt 8)
    (minimal : readLE m (E.sp + 104#64) 8 = 0) :
    CheckedArrives p ⟨evalEntry + 2572, r, m⟩ fun t =>
      t.pc = coreRV64ReadNumberBase ∧ t.mem = m ∧ EvalHold E t.regs ∧ t.regs 20 = third ∧
      t.regs 1 = evalEntry + 5670 ∧ t.regs 10 = E.sp + 288#64 ∧ t.regs 11 = head + 24#64 ∧
      t.regs 12 = 0 ∧ t.regs 13 = word 4 ∧ t.regs 8 = head := by
  obtain ⟨r2, r3, r4, r9, r18, r19, r21, r22, -⟩ := hold.all
  obtain ⟨count3, size, many⟩ := three_operands small
  have v8 := field_access read even 8#64 8 (by decide) (by decide)
  have v0 := first_access read even 8 (by decide) (by decide)
  have version : 1 < (r 22).toNat := by rw [r22, tap]; decide
  refine enterSlice headSlice enterCode 0 linked rfl (by decide) fun code ex => ?_
  rv_steps 1 code ex room [version, decide_true]
  rv_steps 2 code ex room [r9, start, stop, enterThird, ratio, X86.Counts.distance, count3, size,
    many]
  refine enterSlice readSlice readCode 0 linked rfl (by decide) fun code ex => ?_
  rv_steps 1 code ex room [r2, minimal]
  have h24 : word (24 * (count + 3)) + (18446744073709551568#64 + out) = head + 24#64 := by
    rw [at_]
    bv_omega
  have h72 : out + (word (24 * (count + 3)) + 18446744073709551544#64) = head := by
    rw [at_]
    bv_omega
  refine ⟨_, .refl, by dsimp only; decide, rfl, hold.keep (by simp [evalKept, put_apply]), rfl,
    by simp [put_apply]; decide, rfl, h24, rfl, rfl, h72⟩

/-- Behind the constructor the code calls EvalChecksig with the signature at
`head`, the key two headers above it and the execution data. The result byte
starts at one. -/
theorem sigAddCall (linked : Linked p m) (room : Room p 65776 1744 0 E.sp) (hold : EvalHold E r)
    (cells : Cells m E.sp E.cells) (read : Span p.readable E.vec 24)
    (even : E.vec.toNat % 8 = 0) (start : readLE m E.vec 8 = out)
    (stop : readLE m (E.vec + 8#64) 8 = out + word (24 * (count + 3)))
    (at_ : head = out + word (24 * count)) (small : count ≤ 2045) (r8 : r 8 = head) :
    CheckedArrives p ⟨evalEntry + 5670, r, m⟩ fun t =>
      Changes (spots E.sp sigAddSlots) m t.mem ∧ EvalHold E t.regs ∧ t.regs 20 = r 20 ∧
      t.pc = helperEntry ∧ t.regs 1 = evalEntry + 5724 ∧ t.regs 10 = head ∧
      t.regs 11 = head + 48#64 ∧ t.regs 14 = E.exec ∧ t.regs 15 = E.flags ∧
      t.regs 16 = E.checker ∧ t.regs 17 = E.version ∧ readLE t.mem E.sp 8 = E.err ∧
      readLE t.mem (E.sp + 8#64) 8 = E.sp + 203#64 := by
  obtain ⟨r2, r3, r4, r9, r18, r19, r21, r22, r23, r24, r27⟩ := hold.all
  have v8 := field_access read even 8#64 8 (by decide) (by decide)
  have v0 := first_access read even 8 (by decide) (by decide)
  have cell (o : Word) (i : Nat) (w : Word) (mem : (o, i, w) ∈ E.cells) :
      readLE m (E.sp + o) i = w := cells _ mem
  have c48 := cell 48#64 8 E.codeStart (by simp [EvalCall.cells])
  have c56 := cell 56#64 8 E.flags (by simp [EvalCall.cells])
  have c88 := cell 88#64 8 E.checker (by simp [EvalCall.cells])
  have c80 := cell 80#64 8 E.exec (by simp [EvalCall.cells])
  have differ : (out + word (24 * (count + 3)) == out) = false :=
    X86.Counts.differ out (by omega) (by omega)
  refine enterSlice callSlice callCode 0 linked rfl (by decide) fun code ex => ?_
  rv_steps 5 code ex room [r2, r9, r19, r21, r27, r8, start, stop, differ, bne, c48, c56, c88, c80,
    X86.Counts.distance]
  have h48 : word (24 * (count + 3)) + (18446744073709551592#64 + out) = head + 48#64 := by
    rw [at_]
    bv_omega
  refine ⟨_, .refl, ?_, hold.keep (by simp [evalKept, put_apply]), by simp [put_apply],
    by dsimp only; decide, by simp [put_apply]; decide, rfl, h48, rfl, rfl, rfl, rfl, ?_, ?_⟩
  rotate_left
  · exact (X86.StackReads.topSkips _ (by decide)).trans (X86.StackReads.eight _ _ _)
  · refine (X86.StackReads.skip _ _ (by decide)).trans ?_
    exact (X86.StackReads.skipTop _ (by decide)).trans (X86.StackReads.eight _ _ _)
  exact ((Changes.store (off := 8) List.mem_cons_self (by decide)
    (by rw [BitVec.add_zero]) _ _).trans (.store (off := 0) List.mem_cons_self (by decide)
      (by rw [BitVec.add_zero, BitVec.add_zero]) _ _)).trans (.store (off := 0)
        (List.mem_cons_of_mem _ (List.mem_singleton_self _)) (by decide)
        (BitVec.add_zero _).symm _ _)

/-- EvalChecksig has returned. A call that failed leaves the loop. Otherwise
the code calls popstack for the key. -/
theorem sigAddReturned {returned : Bool} (linked : Linked p m) (room : Room p 65776 1744 0 E.sp)
    (hold : EvalHold E r) (answer : r 10 = if returned then 1 else 0)
    (first : readLE m (E.sp + 336#64) 8 = altLo) (last : readLE m (E.sp + 344#64) 8 = altHi) :
    CheckedArrives p ⟨evalEntry + 5724, r, m⟩ fun t =>
      if returned then t.pc = coreRV64PopStackBase ∧ t.regs 1 = evalEntry + 5738 ∧
        t.regs 10 = E.vec ∧ EvalHold E t.regs ∧ t.regs 20 = r 20 ∧ t.mem = m
      else FailedAt r altHi altLo m t := by
  obtain ⟨r2, r3, r4, r9, -⟩ := hold.all
  refine enterSlice afterSlice afterCode 0 linked rfl (by decide) fun code ex => ?_
  cases returned
  · simp only [Bool.false_eq_true, ↓reduceIte] at answer ⊢
    rv_steps 2 code ex room [r2, answer, bne, beq_self_eq_true]
    refine enterSlice failSlice failCode 0 linked rfl (by decide) fun code ex => ?_
    rv_steps 1 code ex room [r2, first, last]
    exact ⟨_, .refl, by dsimp only; decide, by simp [put_apply], rfl, rfl, by simp [put_apply],
      rfl⟩
  · simp only [↓reduceIte] at answer ⊢
    have some : ((1#64 : Word) == 0#64) = false := by decide
    rv_steps 2 code ex room [r2, r9, answer, some, bne]
    exact ⟨_, .refl, by dsimp only; decide, by simp [put_apply]; decide, by simp [put_apply],
      hold.keep (by simp [evalKept, put_apply]), by simp [put_apply], rfl⟩

/-- After the first and the second removal the code calls popstack again. -/
theorem sigAddPop {o : Nat} (linked : Linked p m) (hold : EvalHold E r) (place : o ∈ [5738, 5744]) :
    CheckedArrives p ⟨evalEntry + BitVec.ofNat 64 o, r, m⟩ fun t =>
      t.pc = coreRV64PopStackBase ∧ t.regs 1 = evalEntry + BitVec.ofNat 64 (o + 6) ∧
        t.regs 10 = E.vec ∧ EvalHold E t.regs ∧ t.regs 20 = r 20 ∧ t.mem = m := by
  have r9 := hold.all.2.2.2.1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at place
  rcases place with rfl | rfl
  · refine enterSlice afterSlice afterCode 14 linked rfl (by decide) fun code ex => ?_
    rv_steps 1 code ex linked [r9]
    exact ⟨_, .refl, by dsimp only; decide, by simp [put_apply]; decide, by simp [put_apply],
      hold.keep (by simp [evalKept, put_apply]), by simp [put_apply], rfl⟩
  · refine enterSlice afterSlice afterCode 20 linked rfl (by decide) fun code ex => ?_
    rv_steps 1 code ex linked [r9]
    exact ⟨_, .refl, by dsimp only; decide, by simp [put_apply]; decide, by simp [put_apply],
      hold.keep (by simp [evalKept, put_apply]), by simp [put_apply], rfl⟩

/-- The two calls after the sum is serialized. -/
private theorem sigAddPush {g : Nat → Word} (room' : Room p 65776 1744 0 E.sp)
    (hold : EvalHold E g) (slot : g 8 = E.sp + 840#64) (ratio : g 20 = third) :
    PushCode p E 840#64 g (evalEntry + 5766) (evalEntry + 5774) (evalEntry + 3884)
      (fun q => EvalHold E q ∧ q 20 = third) := by
  intro w site linked
  have hold := hold.back site
  have at_ := (site.kept 8 (by decide)).trans slot
  have ratio := (site.kept 20 (by decide)).trans ratio
  obtain ⟨pcW, r, m⟩ := w
  obtain ⟨pc, top, -⟩ := site
  dsimp only at *
  subst pc
  refine enterSlice afterSlice afterCode 42 linked rfl (by decide) fun code ex => ?_
  rv_steps 1 code ex room' [at_, hold.all.2.2.2.1]
  refine ⟨_, .refl, _, ⟨by dsimp only; decide, rfl, by simp [put_apply]; decide, top,
    fun _ _ => rfl⟩, rfl, rfl, ?_⟩
  intro x site linked null
  have hold' : EvalHold E x.regs := (hold.keep (by simp [evalKept, put_apply])).back site
  have ratio' : x.regs 20 = third := (site.kept 20 (by decide)).trans ratio
  obtain ⟨pcX, r', m'⟩ := x
  obtain ⟨pc, top, -⟩ := site
  dsimp only at *
  subst pc
  refine enterSlice afterSlice afterCode 50 linked rfl (by decide) fun code ex => ?_
  rv_steps 1 code ex room' [top, null, beq_self_eq_true]
  exact ⟨_, .refl, by dsimp only; decide,
    ⟨hold'.keep (by simp [evalKept, put_apply]), ratio'⟩, rfl⟩

/-- After the third removal the sum of the result byte and the number goes to
CScriptNum::serialize, and the vector onto the stack. -/
theorem sigAddSerialize (linked : Linked p m) (room' : Room p 65776 1744 0 E.sp)
    (hold : EvalHold E r) (ratio : r 20 = third) (bitAt : readLE m (E.sp + 203#64) 1 = b)
    (numAt : readLE m (E.sp + 288#64) 8 = x) :
    CheckedArrives p ⟨evalEntry + 5750, r, m⟩ (fun t => ∃ g,
      Calling E.sp g m coreRV64ScriptNumBase (evalEntry + 5766) t ∧
      t.regs 10 = E.sp + 840#64 ∧ t.regs 11 = b + x ∧
      PushCode p E 840#64 g (evalEntry + 5766) (evalEntry + 5774) (evalEntry + 3884)
        (fun q => EvalHold E q ∧ q 20 = third)) := by
  refine enterSlice afterSlice afterCode 26 linked rfl (by decide) fun code ex => ?_
  rv_steps 1 code ex room' [hold.all.1, bitAt, numAt]
  exact ⟨_, .refl, _, ⟨by dsimp only; decide, rfl, by simp [put_apply]; decide, hold.all.1,
    fun _ _ => rfl⟩, rfl, rfl, sigAddPush room' (hold.keep (by simp [evalKept, put_apply])) rfl
    (by simp [put_apply, ratio])⟩

end BtcLean.Impl.ISA.RV64.CoreEval
