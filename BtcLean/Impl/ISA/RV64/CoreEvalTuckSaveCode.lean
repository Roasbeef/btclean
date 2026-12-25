import BtcLean.Impl.ISA.RV64.CoreEvalPushPart

/-!
  # The copy of OP_TUCK on RV64

  Checked claims:
  * `tuckFew`: with fewer than two elements the handler fails.
  * `tuckStart`: otherwise it finds the address of the top header.
  * `tuckSave`: the code copies the top element to the frame. It has one
    place for a full stack and one for a stack with room.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put_apply)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (saved)
open CoreSpend
open StackBlock (spots)

set_option maxRecDepth 65536

private def beginRaw := isa_region coreRV64EvalScript 3512 16
private def failRaw := isa_region coreRV64EvalScript 14342 20
private def bodyRaw := isa_region coreRV64EvalScript 3528 122
private def stubRaw := isa_region coreRV64EvalScript 11034 6
private def smallRaw := isa_region coreRV64EvalScript 12704 20

private def beginCode := beginRaw.val
private def failCode := failRaw.val
private def bodyCode := bodyRaw.val
private def stubCode := stubRaw.val
private def smallCode := smallRaw.val

private def beginSlice : Slice := ⟨3512, beginCode, by decide +kernel, _, by decide +kernel,
  beginRaw.property⟩
private def failSlice : Slice := ⟨14342, failCode, by decide +kernel, _, by decide +kernel,
  failRaw.property⟩
private def bodySlice : Slice := ⟨3528, bodyCode, by decide +kernel, _, by decide +kernel,
  bodyRaw.property⟩
private def stubSlice : Slice := ⟨11034, stubCode, by decide +kernel, _, by decide +kernel,
  stubRaw.property⟩
private def smallSlice : Slice := ⟨12704, smallCode, by decide +kernel, _, by decide +kernel,
  smallRaw.property⟩

/-- OP_TUCK finds too few elements. -/
theorem tuckFew : FewCode 3512 1 := by
  intro p m E out r count cap b hold few
  obtain ⟨r2, -, -, r9, -, r19, -⟩ := hold.all
  have room := b.room
  have first := b.first
  have last := b.last
  have alt := b.alt
  have altEnd := b.altEnd
  have errWrite := b.errWrite
  have v8 := field_access b.readVec b.evenVec 8#64 8 (by decide) (by decide)
  have v0 := first_access b.readVec b.evenVec 8 (by decide) (by decide)
  have null : (E.err == 0#64) = false := by simpa using b.errSome
  have test : ¬24 < (word (24 * count)).toNat := by
    rw [X86.Counts.value (by omega)]
    omega
  refine enterSlice beginSlice beginCode 0 b.linked rfl (by decide) fun code ex => ?_
  rv_steps 2 code ex room [r2, r9, first, last, X86.Counts.distance, test]
  refine enterSlice failSlice failCode 0 b.linked rfl (by decide) fun code ex => ?_
  rv_steps 3 code ex room [r2, alt, altEnd, r19, null]
  exact ⟨_, .refl, by dsimp only; decide, by simp [put_apply], rfl, rfl, rfl, rfl⟩

/-- OP_TUCK finds the address of the top header. -/
theorem tuckStart {p : Permissions} {E : EvalCall} {out : Word} {count total cap : Nat} {u : State}
    (size : total = count + 1) (some : 0 < count) (b : Body p u.mem E out total cap)
    (site : EvalSite E (evalEntry + 3512#64) u) : CheckedArrives p u fun t =>
      t.mem = u.mem ∧ Reach E 3532 [(8, out + word (24 * count))] t := by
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
  have v8 := field_access b.readVec b.evenVec 8#64 8 (by decide) (by decide)
  have v0 := first_access b.readVec b.evenVec 8 (by decide) (by decide)
  have test : 24 < (word (24 * (count + 1))).toNat := by
    rw [X86.Counts.value (by omega)]
    omega
  have less : word (24 * (count + 1)) + 18446744073709551592#64 = word (24 * count) := by
    simp only [word]
    bv_omega
  refine enterSlice beginSlice beginCode 0 b.linked rfl (by decide) fun code ex => ?_
  rv_steps 1 code ex room [r2, r9, first, last, test, X86.Counts.distance]
  refine enterSlice bodySlice bodyCode 0 b.linked rfl (by decide) fun code ex => ?_
  rv_steps 1 code ex room [r2, less] 4
  exact ⟨_, .refl, rfl, ⟨by dsimp only; decide, hold.keep (by simp [evalKept, put_apply])⟩, by
    simp [Regs, put_apply]⟩

/-- The state between the copy and the insertion. X25 has the end of the stack,
X26 the address of the second header from the end, and X8 that of the copy. -/
def TuckCopied (E : EvalCall) (v : State) : Prop :=
  EvalHold E v.regs ∧ Regs [(25, readLE v.mem (E.vec + 8#64) 8),
    (26, readLE v.mem (E.vec + 8#64) 8 - 48#64), (8, E.sp + 720#64)] v.regs ∧
    v.pc = evalEntry + BitVec.ofNat 64
      (if readLE v.mem (E.vec + 8#64) 8 = readLE v.mem (E.vec + 16#64) 8 then 12478 else 3650)

private theorem tuckSaveEnter : SaveEnter 3532 3578 20 720#64 [] := by
  save_enter bodySlice bodyCode 4 stubSlice stubCode 720 5

private theorem tuckTaken : ∀ p, TakenCode p (evalEntry + 3578#64) := by
  copy_taken bodySlice bodyCode 50 52

private theorem tuckHold : SaveHold 3578 3622 12704 20 720#64 []
    (fun n => [(8, word n)]) (fun a n b => [(15, b), (11, a), (14, 1#64), (8, word n)]) := by
  rv_save_hold bodySlice bodyCode 52 2 2

private theorem tuckByte : ByteSite 12704 3624
    (fun a n b => [(15, b), (11, a), (14, 1#64), (8, word n)])
    (fun _ n b => [(15, b), (8, word n)]) := by
  copy_byte smallSlice smallCode 2

private theorem tuckBack : BackSite 3622 3624 (fun _ n => [(8, word n)])
    (fun _ n b => [(15, b), (8, word n)]) := by
  copy_back bodySlice bodyCode 94 96

private theorem tuckTail {below : Nat} : SaveTail 3624 below 720#64 (fun _ => True)
    (fun _ n b => [(15, b), (8, word n)]) (fun E _ _ => TuckCopied E) := by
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
  refine enterSlice bodySlice bodyCode 96 body.linked rfl (by decide) fun code ex => ?_
  by_cases full : out + word (24 * total) = out + word (24 * cap)
  · have same : (out + word (24 * total) == out + word (24 * cap)) = true := by simp [full]
    rv_steps 3 code ex room [r2, r9, last, stop, regs, same, bne]
    refine ⟨_, .refl, by rv_norm [BitVec.add_zero], hold.keep (by simp [evalKept, put_apply]),
      by simp (disch := decide) [Regs, put_apply, foreignField away, last,
        BitVec.sub_eq_add_neg, BitVec.add_assoc], ?_⟩
    dsimp only
    simp (disch := decide) only [foreignField away, last, stop]
    rw [ite_eq_left full]
    decide
  · have same : (out + word (24 * total) == out + word (24 * cap)) = false := by simpa using full
    rv_steps 2 code ex room [r2, r9, last, stop, regs, same, bne]
    refine ⟨_, .refl, by rv_norm [BitVec.add_zero], hold.keep (by simp [evalKept, put_apply]),
      by simp (disch := decide) [Regs, put_apply, foreignField away, last,
        BitVec.sub_eq_add_neg, BitVec.add_assoc], ?_⟩
    dsimp only
    simp (disch := decide) only [foreignField away, last, stop]
    rw [ite_eq_right full]
    decide

/-- The copy of OP_TUCK. -/
theorem tuckSave : SavePart 3532 3578 3622 12704 20 1 720#64 [] (fun n => [(8, word n)])
    (fun a n b => [(15, b), (11, a), (14, 1#64), (8, word n)]) (fun E _ _ => TuckCopied E) :=
  SaveSite.same tuckSaveEnter tuckTaken tuckHold tuckByte tuckBack tuckTail (by decide)
    (by decide) (by simp [saved])

end BtcLean.Impl.ISA.RV64.CoreEval
