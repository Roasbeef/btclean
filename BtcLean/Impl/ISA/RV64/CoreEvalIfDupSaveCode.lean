import BtcLean.Impl.ISA.RV64.CoreEvalPushPart

/-!
  # The copy of OP_IFDUP on RV64

  Checked claims:
  * `ifDupFew`: with an empty stack the handler fails.
  * `ifDupStart`: otherwise it finds the address of the top header.
  * `ifDupSave`: the code copies the top element to the frame. X16 has the
    address of the copy.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put_apply DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (saved)
open CoreSpend
open StackBlock (spots)

set_option maxRecDepth 65536

private def beginRaw := isa_region coreRV64EvalScript 2708 16
private def failRaw := isa_region coreRV64EvalScript 14786 20
private def bodyRaw := isa_region coreRV64EvalScript 2724 112
private def stubRaw := isa_region coreRV64EvalScript 11028 6
private def smallRaw := isa_region coreRV64EvalScript 12836 22
private def byteRaw := isa_region coreRV64EvalScript 14066 22

private def beginCode := beginRaw.val
private def failCode := failRaw.val
private def bodyCode := bodyRaw.val
private def stubCode := stubRaw.val
private def smallCode := smallRaw.val
private def byteCode := byteRaw.val

private def beginSlice : Slice := ⟨2708, beginCode, by decide +kernel, _, by decide +kernel,
  beginRaw.property⟩
private def failSlice : Slice := ⟨14786, failCode, by decide +kernel, _, by decide +kernel,
  failRaw.property⟩
private def bodySlice : Slice := ⟨2724, bodyCode, by decide +kernel, _, by decide +kernel,
  bodyRaw.property⟩
private def stubSlice : Slice := ⟨11028, stubCode, by decide +kernel, _, by decide +kernel,
  stubRaw.property⟩
private def smallSlice : Slice := ⟨12836, smallCode, by decide +kernel, _, by decide +kernel,
  smallRaw.property⟩
private def byteSlice : Slice := ⟨14066, byteCode, by decide +kernel, _, by decide +kernel,
  byteRaw.property⟩

/-- OP_IFDUP finds an empty stack. -/
theorem ifDupFew : FewCode 2708 0 := by
  intro p m E out r count cap b hold few
  obtain ⟨r2, -, -, r9, -, r19, -⟩ := hold.all
  obtain rfl : count = 0 := by omega
  have room := b.room
  have first := b.first
  have last : readLE m (E.vec + 8#64) 8 = out := b.last.trans (BitVec.add_zero out)
  have alt := b.alt
  have altEnd := b.altEnd
  have errWrite := b.errWrite
  have v8 := field_access b.readVec b.evenVec 8#64 8 (by decide) (by decide)
  have v0 := first_access b.readVec b.evenVec 8 (by decide) (by decide)
  have null : (E.err == 0#64) = false := by simpa using b.errSome
  refine enterSlice beginSlice beginCode 0 b.linked rfl (by decide) fun code ex => ?_
  rv_steps 2 code ex room [r2, r9, first, last, bne, beq_self_eq_true]
  refine enterSlice failSlice failCode 0 b.linked rfl (by decide) fun code ex => ?_
  rv_steps 3 code ex room [r2, alt, altEnd, r19, null]
  exact ⟨_, .refl, by dsimp only; decide, by simp [put_apply], rfl, rfl, rfl, rfl⟩

/-- OP_IFDUP finds the address of the top header. -/
theorem ifDupStart {p : Permissions} {E : EvalCall} {out : Word} {count total cap : Nat} {u : State}
    (size : total = count + 1) (b : Body p u.mem E out total cap)
    (site : EvalSite E (evalEntry + 2708#64) u) : CheckedArrives p u fun t =>
      t.mem = u.mem ∧ Reach E 2734 [(8, out + word (24 * count))] t := by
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
  have differ := X86.Counts.differ out (n := 24 * (count + 1)) (by omega) (by omega)
  have some : (word (24 * (count + 1)) == 0#64) = false := by
    rw [show (0#64 : Word) = word 0 from rfl, X86.Counts.same (by omega) (by decide)]
    simp
  have less : word (24 * (count + 1)) + 18446744073709551592#64 = word (24 * count) := by
    simp only [word]
    bv_omega
  refine enterSlice beginSlice beginCode 0 b.linked rfl (by decide) fun code ex => ?_
  rv_steps 1 code ex room [r2, r9, first, last, bne, differ, X86.Counts.distance]
  refine enterSlice bodySlice bodyCode 0 b.linked rfl (by decide) fun code ex => ?_
  rv_steps 2 code ex room [r2, some, bne, less] 10
  exact ⟨_, .refl, rfl, ⟨by dsimp only; decide, hold.keep (by simp [evalKept, put_apply])⟩, by
    simp [Regs, put_apply]⟩

/-- The state between the copy and the test. X16 has the address of the copy,
X8 and X20 its size. The test of an empty element is left out. -/
def IfDupReady (E : EvalCall) (len : Nat) (v : State) : Prop :=
  Reach E (if len = 0 then 2900 else 2836)
    [(16, readLE v.mem (E.sp + 608#64) 8 - word len), (8, word len), (20, word len)] v

private theorem ifDupEnter : SaveEnter 2734 2780 20 600#64 [] 16 := by
  save_enter bodySlice bodyCode 10 stubSlice stubCode 600 5

private theorem ifDupTaken : ∀ p, TakenCode p (evalEntry + 2780#64) 16 := by
  copy_taken bodySlice bodyCode 56 58

private theorem ifDupHold : SaveHold 2780 2826 12836 20 600#64 []
    (fun n => [(8, word n), (20, word n)])
    (fun a n b => [(16, b), (11, a), (8, word n), (20, word n), (15, 1#64)]) 16 := by
  rv_save_hold bodySlice bodyCode 58 2 2

/-- The copy of at most one byte. The end of the contents is stored before the
byte. -/
private theorem ifDupSmall {p : Permissions} {E : EvalCall} {out ptr b : Word} {total cap len : Nat}
    {r : Nat → Word} {m : Memory} (few : len ≤ 1) (body : Body p m E out total cap)
    (hold : EvalHold E r)
    (regs : Regs [(16, b), (11, ptr), (8, word len), (20, word len), (15, 1#64)] r)
    (access : len = 1 → DataAccess p.readable ptr 1 ∧ DataAccess p.writable b 1 ∧
      Apart (b, 1) E.range) :
    CheckedArrives p ⟨evalEntry + 12836#64, r, m⟩ fun v =>
      v.mem = storeLE 8 (copiedOne m b ptr len) (E.sp + 600#64 + 8#64) (b + word len) ∧
        IfDupReady E len v := by
  simp only [Regs, List.forall_mem_cons] at regs
  have r2 := hold.all.1
  have room := body.room
  refine enterSlice smallSlice smallCode 0 body.linked rfl (by decide) fun code ex => ?_
  by_cases one : len = 1
  · subst one
    obtain ⟨from_, into, away⟩ := access rfl
    rv_steps 1 code ex room [regs, show (word 1 == 1#64) = true by decide]
    refine enterSlice byteSlice byteCode 0 body.linked rfl (by decide) fun code ex => ?_
    rv_steps 3 code ex room [r2, regs]
    have same : ∀ x, storeLE 1 (storeLE 8 m (E.sp + 608#64) (b + 1#64)) b x =
        storeLE 8 (storeLE 1 m b x) (E.sp + 608#64) (b + 1#64) := fun x =>
      store_swap (away.mono_right (E.slot 608#64 8 (by decide)))
    refine ⟨_, .refl, ?_, ⟨by dsimp only; decide, hold.keep (by simp [evalKept, put_apply])⟩, ?_⟩
    · simp [copiedOne, same, word]
    · simp [Regs, put_apply, regs, same, word, X86.StackReads.eight]
  · obtain rfl : len = 0 := by omega
    rv_steps 4 code ex room [r2, regs, bne, show (word 0 == 1#64) = false by decide,
      show (word 0 == 0#64) = true by decide]
    refine ⟨_, .refl, by rv_norm [copiedOne, one, word], ⟨by dsimp only; decide,
      hold.keep (by simp [evalKept, put_apply])⟩, ?_⟩
    simp [Regs, put_apply, regs, word, X86.StackReads.eight]

/-- The code after memmove. -/
private theorem ifDupMany {p : Permissions} {E : EvalCall} {out b : Word} {total cap len : Nat}
    {r : Nat → Word} {m : Memory} (some : len ≠ 0) (body : Body p m E out total cap)
    (hold : EvalHold E r) (regs : Regs [(8, word len), (20, word len)] r) (block : r 10 = b) :
    CheckedArrives p ⟨evalEntry + 2826#64, r, m⟩ fun v =>
      v.mem = storeLE 8 m (E.sp + 600#64 + 8#64) (b + word len) ∧ IfDupReady E len v := by
  simp only [Regs, List.forall_mem_cons] at regs
  have r2 := hold.all.1
  have room := body.room
  refine enterSlice bodySlice bodyCode 102 body.linked rfl (by decide) fun code ex => ?_
  rv_steps 1 code ex room [r2, regs, block]
  refine ⟨_, .refl, by rv_norm [word], ⟨by rw [ite_eq_right some]; dsimp only; decide,
    hold.keep (by simp [evalKept, put_apply])⟩, ?_⟩
  simp [Regs, put_apply, regs, X86.StackReads.eight]

/-- The copy of OP_IFDUP. -/
theorem ifDupSave {p : Permissions} {E : EvalCall} {out src ptr : Word} {count total cap len : Nat}
    {u : State} (at_ : src = out + word (24 * count)) (size : total = count + 1) (short : len ≤ 520)
    (site : Reach E 2734 [(8, src)] u) :
    SaveCode p E out total cap src 600#64 ptr len u (evalEntry + 2780#64) (evalEntry + 2826#64)
      (evalEntry + 12836#64) [(8, src), (20, word len)] [(8, word len), (20, word len)]
      (fun b => [(16, b), (11, ptr), (8, word len), (20, word len), (15, 1#64)])
      (IfDupReady E len) 16 :=
  have lt : count < total := by omega
  ⟨by decide, by simp [saved],
    fun body begin_ end_ => ifDupEnter at_ lt short site body begin_ end_,
    ifDupTaken p, fun _ _ _ body begin_ end_ holdR regs block =>
      ifDupHold at_ lt short body begin_ end_ holdR regs block,
    fun few _ _ _ body _ hold regs access => ifDupSmall few body hold regs access,
    fun many _ _ _ body hold regs block => ifDupMany (by omega) body hold regs block⟩

end BtcLean.Impl.ISA.RV64.CoreEval
