import BtcLean.Impl.ISA.X86.InterpreterCopySteps

/-!
  # The copy of OP_PICK and OP_ROLL on x86-64

  Both opcodes first copy the element to a vector in the frame. The code then
  compares the opcode with OP_ROLL. OP_PICK goes on with the push. OP_ROLL
  first removes the element.

  Checked claims:
  * The machine steps of each part of the copy.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open StackBlock (spots)

set_option maxRecDepth 65536

private def saveRaw := isa_region coreAMD64EvalScript 12951 147
private def saveCode := saveRaw.val
private def savePart : Slice := ⟨12951, saveCode, _, by decide +kernel, saveRaw.property⟩

private def nullRaw := isa_region coreAMD64EvalScript 13307 7
private def nullCode := nullRaw.val
private def nullPart : Slice := ⟨13307, nullCode, _, by decide +kernel, nullRaw.property⟩

private def byteRaw := isa_region coreAMD64EvalScript 13544 16
private def byteCode := byteRaw.val
private def bytePart : Slice := ⟨13544, byteCode, _, by decide +kernel, byteRaw.property⟩

variable {j : Nat} {x : Word}

/-- What the registers hold before the copy: the header and the index. -/
def pickReady (x : Word) (head : Word) (r : Nat → Word) : Prop :=
  r 13 = head ∧ r 3 = x ∧ r 16 = 0#64 ∧ r 17 = 0#64

/-- The code finds the element and asks for a block. -/
theorem pickFirst (pos : 0 < j) : SaveStart 800#64 j 0 12951 13003 13000
    (fun _ => pickReady x) (fun head n g => g 13 = head ∧ g 14 = word n ∧ g 3 = x) := by
  intro p m fs sp vec out head a r f n count cap b _ top frame at_ place h0 h1 short
  obtain ⟨at_, index, z0, z1⟩ := at_
  obtain ⟨linked, room, vecAt, read, -, away, first, last, -, fits, small, rd, wr, far, -⟩ := b
  have R := rd count 1 (by decide) (by omega)
  have D := far count 1 (by decide) (by omega)
  rw [← place] at R D
  have R0 : UserSpan p.readable head 8 := by simpa using R.field 0 8 (by decide)
  have R1 : UserSpan p.readable (head + 8#64) 8 := R.field 8 8 (by decide)
  refine enterSlice savePart saveCode 0 linked rfl (by decide) fun code ex => ?_
  x86_steps 2 code ex room [frame, at_, z0, z1, h0, h1, foreignField D, foreignFirst D,
    Counts.distance]
  request_code code ex room linked top frame short (put r 14 (word n)) (put r 14 (word n))
    nullPart nullCode 0 (List.forall_mem_cons.mpr ⟨room.store 56#64 8 (by decide),
      List.forall_mem_singleton.mpr (room.store 800#64 24 (by decide))⟩) [frame, at_, index]

/-- The registers of the copy. -/
def pickFirstRegs (x : Word) (g : Nat → Word) (_ : Word) (n : Nat) (b : Word) : Nat → Word :=
  put (put (put g 3 x) 14 (b + word n)) 13 (word n)

/-- The copy starts. -/
theorem pickFirstHold (pos : 0 < j) : SaveHold 800#64 j 13003 13061 (fun _ => 13064)
    (fun head n g => g 13 = head ∧ g 14 = word n ∧ g 3 = x) (pickFirstRegs x)
    (fun _ b t => t.regs 1 = b) := by
  intro p fs sp vec out head a w g n count cap at_ short frame ok m b r f body top kept block spill
    h0 h1 from_ into
  obtain ⟨linked, room, -, -, -, -, -, -, -, fits, small, rd, -, far, -⟩ := body
  have R := rd count 1 (by decide) (by omega)
  have D := far count 1 (by decide) (by omega)
  rw [← at_] at R D
  have R0 : UserSpan p.readable head 8 := by simpa using R.field 0 8 (by decide)
  have R1 : UserSpan p.readable (head + 8#64) 8 := R.field 8 8 (by decide)
  obtain ⟨g1, g2, g3⟩ := ok
  split_regs kept pickFirstRegs
  obtain ⟨q3, q5, q12, q13, q14, q15⟩ := kept
  refine enterSlice savePart saveCode 52 linked rfl (by decide) fun code ex => ?_
  x86_steps 3 code ex room [q3, q5, q12, q13, q14, q15, g1, g2, g3, frame, block, h0, h1,
    foreignField D, foreignFirst D, Counts.distance, sizeFew short]
  copy_code code ex room linked top block from_ into (room.store 800#64 24 (by decide)) bytePart
    byteCode 0 [pickFirstRegs, q3, q5, q12, q13, q14, q15, g1, g2, g3, BitVec.add_comm b]

/-- The new block for the copy. -/
theorem pickFirstGot (p : Permissions) : GotCode p 13000 13003 := by
  got_code savePart saveCode 49 52

/-- The copy returns. -/
theorem pickFirstBack (p : Permissions) (fs sp vec out : Word) (count cap : Nat) (g : Nat → Word)
    (n : Nat) (_ : 1 < n) : BackCode p fs sp vec out count cap
      (pickFirstRegs x g (out + word (24 * count)) n) 13061 13064
      (fun b t => t.regs 1 = b) := by
  back_code savePart saveCode 110 113

/-- The copy for OP_PICK is complete. -/
theorem pickFirstFinish : SaveFinish 800#64 (fun _ => 13064) (fun _ => 13098) (pickFirstRegs x)
    (fun _ b t => t.regs 1 = b) (fun _ place _ _ r => r 13 = place) (· = 0x79#64) := by
  intro n p m fs sp vec out b g r f count cap body top frame kept block op
  beta_reduce at *
  obtain ⟨linked, room, vecAt, read, -, away, first, last, -, -, -, -, -, -, -⟩ := body
  have r8 : UserSpan p.readable (vec + 8#64) 8 := read.field 8 8 (by decide)
  dsimp only at block
  split_regs kept pickFirstRegs
  obtain ⟨q3, q5, q12, q13, q14, q15⟩ := kept
  refine enterSlice savePart saveCode 113 linked rfl (by decide) fun code ex => ?_
  x86_steps 2 code ex room [q3, q13, q14, q15, frame, vecAt, block, op, last, foreignField away,
    foreignFirst away]
  exact ⟨by dsimp only; decide, _, .refl, by simp [put_apply, frame], by simp [put_apply],
    ⟨by dsimp only; decide, rfl, top, fun _ _ => rfl, rfl⟩, by simp [put_apply]⟩

/-- The copy for OP_ROLL is complete. -/
theorem rollFirstFinish : SaveFinish 800#64 (fun _ => 13064) (fun _ => 13364) (pickFirstRegs x)
    (fun _ b t => t.regs 1 = b) (fun _ place _ _ r => r 13 = place ∧ r 3 = x) (· = 0x7a#64) := by
  intro n p m fs sp vec out b g r f count cap body top frame kept block op
  beta_reduce at *
  obtain ⟨linked, room, vecAt, read, -, away, first, last, -, -, -, -, -, -, -⟩ := body
  have r8 : UserSpan p.readable (vec + 8#64) 8 := read.field 8 8 (by decide)
  dsimp only at block
  split_regs kept pickFirstRegs
  obtain ⟨q3, q5, q12, q13, q14, q15⟩ := kept
  refine enterSlice savePart saveCode 113 linked rfl (by decide) fun code ex => ?_
  x86_steps 2 code ex room [q3, q13, q14, q15, frame, vecAt, block, op, last, foreignField away,
    foreignFirst away]
  exact ⟨by dsimp only; decide, _, .refl, by simp [put_apply, frame], by simp [put_apply],
    ⟨by dsimp only; decide, rfl, top, fun _ _ => rfl, rfl⟩, by simp [put_apply], q3⟩

end BtcLean.Impl.ISA.X86.Interpreter
