import BtcLean.Impl.ISA.RV64.CoreEvalPushPart

/-!
  # The copy of OP_PICK and OP_ROLL on RV64

  Checked claims:
  * `pickSave`: the code copies the element with its header at X8 to the
    frame, stores the end of the contents and reads the opcode.
  * `pickTurn`: after the copy the code for OP_PICK pushes it, and the code for
    OP_ROLL removes the element.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put_apply)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (saved)
open CoreSpend
open StackBlock (spots)

set_option maxRecDepth 65536

private def bodyRaw := isa_region coreRV64EvalScript 8638 108
private def stubRaw := isa_region coreRV64EvalScript 11092 8
private def byteRaw := isa_region coreRV64EvalScript 12626 20

private def bodyCode := bodyRaw.val
private def stubCode := stubRaw.val
private def byteCode := byteRaw.val

private def bodySlice : Slice := ⟨8638, bodyCode, by decide +kernel, _, by decide +kernel,
  bodyRaw.property⟩
private def stubSlice : Slice := ⟨11092, stubCode, by decide +kernel, _, by decide +kernel,
  stubRaw.property⟩
private def byteSlice : Slice := ⟨12626, byteCode, by decide +kernel, _, by decide +kernel,
  byteRaw.property⟩

variable {i : Nat}

/-- The registers that the copy does not use. X26 has the index. -/
abbrev pickKeep (i : Nat) : List (Nat × Word) := [(26, word i), (20, third)]

/-- The state after the copy. X14 has the opcode. -/
def PickCopied (i : Nat) (E : EvalCall) (v : State) : Prop :=
  Reach E 8730 (pickKeep i) v ∧
    v.regs 14 = ((readLE v.mem (E.sp + 204#64) 4).truncate 32).signExtend 64

private theorem pickSaveEnter : SaveEnter 8638 8680 25 696#64 (pickKeep i) := by
  save_enter bodySlice bodyCode 0 stubSlice stubCode 696 4

private theorem pickTaken : ∀ p, TakenCode p (evalEntry + 8680#64) := by
  copy_taken bodySlice bodyCode 42 44

private theorem pickHold : SaveHold 8680 8720 12626 25 696#64 (pickKeep i)
    (fun n => (8, word n) :: pickKeep i)
    (fun a n b => (15, b) :: (11, a) :: (14, 1#64) :: (8, word n) :: pickKeep i) := by
  rv_save_hold bodySlice bodyCode 44 1 2

private theorem pickByte : ByteSite 12626 8722
    (fun a n b => (15, b) :: (11, a) :: (14, 1#64) :: (8, word n) :: pickKeep i)
    (fun _ n b => (15, b) :: (8, word n) :: pickKeep i) := by
  copy_byte byteSlice byteCode 1

private theorem pickBack : BackSite 8720 8722 (fun _ n => (8, word n) :: pickKeep i)
    (fun _ n b => (15, b) :: (8, word n) :: pickKeep i) := by
  copy_back bodySlice bodyCode 82 84

private theorem pickTail {below : Nat} : SaveTail 8722 below 696#64 (fun _ => True)
    (fun _ n b => (15, b) :: (8, word n) :: pickKeep i)
    (fun E _ _ => PickCopied i E) := by
  intro p E out src ptr b count total cap len t _ _ _ _ body ready
  obtain ⟨pc, r, m⟩ := t
  obtain ⟨⟨pcE, hold⟩, regs⟩ := ready
  dsimp only at *
  subst pcE
  simp only [Regs, List.forall_mem_cons] at regs
  have r2 := hold.all.1
  have room := body.room
  refine enterSlice bodySlice bodyCode 84 body.linked rfl (by decide) fun code ex => ?_
  rv_steps 1 code ex room [r2, regs] 92
  refine ⟨_, .refl, by rv_norm [BitVec.add_zero], ⟨⟨by dsimp only; decide,
    hold.keep (by simp [evalKept, put_apply])⟩, by simp [Regs, put_apply, regs]⟩, ?_⟩
  dsimp only
  rv_norm [put_apply]
  rfl

/-- The copy of the element that is `below` places below the end of the stack. -/
theorem pickSave {below : Nat} (pos : 0 < below) :
    SavePart 8638 8680 8720 12626 25 below 696#64 (pickKeep i) (fun n => (8, word n) :: pickKeep i)
      (fun a n b => (15, b) :: (11, a) :: (14, 1#64) :: (8, word n) :: pickKeep i)
      (fun E _ _ => PickCopied i E) :=
  SaveSite.same pickSaveEnter pickTaken pickHold pickByte pickBack pickTail (by decide) pos
    (by simp [saved, pickKeep])

/-- The opcode decides about the next part. X25 gets the end of the stack. -/
theorem pickTurn {p : Permissions} {E : EvalCall} {out : Word} {count cap : Nat} {v : State}
    {roll : Bool} (b : Body p v.mem E out count cap) (site : PickCopied i E v)
    (opcode : readLE v.mem (E.sp + 204#64) 4 = if roll then 122#64 else 121#64) :
    CheckedArrives p v fun t => t.mem = v.mem ∧
      Reach E (if roll then 12212 else 8742) ((25, out + word (24 * count)) :: pickKeep i) t := by
  obtain ⟨pc, r, m⟩ := v
  obtain ⟨⟨⟨pcE, hold⟩, regs⟩, r14⟩ := site
  dsimp only at *
  subst pcE
  simp only [Regs, List.forall_mem_cons] at regs
  have r9 := hold.all.2.2.2.1
  have last := b.last
  have v8 := field_access b.readVec b.evenVec 8#64 8 (by decide) (by decide)
  rw [opcode] at r14
  have test : (r 14 == 122#64) = roll := by
    rw [r14]
    cases roll <;> decide
  refine enterSlice bodySlice bodyCode 92 b.linked rfl (by decide) fun code ex => ?_
  cases roll <;>
  · rv_steps 1 code ex b.linked [r9, last, test]
    exact ⟨_, .refl, rfl, ⟨by dsimp only; decide, hold.keep (by simp [evalKept, put_apply])⟩,
      by simp [Regs, put_apply, regs]⟩

end BtcLean.Impl.ISA.RV64.CoreEval
