import BtcLean.Impl.ISA.RV64.CoreEvalHelperPush
import BtcLean.Impl.ISA.RV64.CoreEvalIfDupSaveCode
import BtcLean.Impl.ISA.RV64.CoreEvalIfTest

/-!
  # The test of OP_IFDUP on RV64

  The handler looks for the first byte of the copy that is not zero. A true
  element leads to a call of the push function. A false element goes to the
  release of the copy.

  Checked claims:
  * `ifDupTest`: the test agrees with the reference function `castToBool`.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE put_apply)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (castToBool castToBool_zero_cons)
open CoreSpend

set_option maxRecDepth 65536

private def testRaw := isa_region coreRV64EvalScript 2836 52
private def testCode := testRaw.val
private def testSlice : Slice := ⟨2836, testCode, by decide +kernel, _, by decide +kernel,
  testRaw.property⟩

variable {p : Permissions} {m : Memory} {E : EvalCall} {data : Word} {r : Nat → Word}
  {i left : Nat} {bytes : List UInt8}

/-- The handler calls the push function for a true element. For a false one it
goes to the release. X16 has the address of the copy and X20 its size. -/
def IfDupChosen (E : EvalCall) (m : Memory) (data : Word) (len : Nat) (bit : Bool) (t : State) :
    Prop :=
  t.mem = m ∧ EvalHold E t.regs ∧
    if bit then t.pc = coreRV64StackPushBase ∧ t.regs 1 = evalEntry + 2888#64 ∧
      t.regs 10 = E.vec ∧ t.regs 11 = E.sp + 600#64
    else t.pc = evalEntry + 2900#64 ∧ Regs [(16, data), (20, word len)] t.regs

/-- The call of the push function. -/
private theorem chosenTrue (linked : Linked p m) (hold : EvalHold E r) :
    CheckedArrives p ⟨evalEntry + 2878, r, m⟩ (IfDupChosen E m data bytes.length true) := by
  obtain ⟨r2, -, -, r9, -⟩ := hold.all
  refine enterSlice testSlice testCode 42 linked rfl (by decide) fun code ex => ?_
  rv_steps 1 code ex linked [r2, r9]
  exact ⟨_, .refl, rfl, hold.keep (by simp [evalKept, put_apply]), by dsimp only; decide, rfl, rfl,
    rfl⟩

/-- The search for the first byte that is not zero. -/
private theorem ifDupLoop (linked : Linked p m) (hold : EvalHold E r) (at_ : r 16 = data)
    (size : r 8 = word bytes.length) (size2 : r 20 = word bytes.length) (index : r 15 = word i)
    (same : r 14 = word i) (small : bytes.length ≤ 520) (can : Span p.readable data bytes.length)
    (from_ : ShaReply.argument m data (word bytes.length) = bytes)
    (more : i + left = bytes.length) (pos : 0 < left) :
    CheckedArrives p ⟨evalEntry + 2854, r, m⟩
      (IfDupChosen E m data bytes.length (castToBool (bytes.drop i))) := by
  induction left generalizing i r with
  | zero => omega
  | succ left hyp =>
    have lt : i < bytes.length := by omega
    have byte := slice_byte from_ lt
    have load : DataAccess p.readable (data + word i) 1 :=
      ⟨Nat.mod_one _, can.field i 1 (by omega)⟩
    refine enterSlice testSlice testCode 18 linked rfl (by decide) fun code' ex => ?_
    rw [List.drop_eq_getElem_cons lt]
    by_cases zero : bytes[i] = 0
    · have test := byteZero.trans (decide_eq_true zero)
      rw [zero, castToBool_zero_cons]
      rv_steps 1 code' ex linked [at_, size, index, same, Btcd.RiscV.readByte, byte, test]
      have values := And.intro (X86.Counts.value (show i + 1 < 2 ^ 64 by omega))
        (X86.Counts.value (show bytes.length < 2 ^ 64 by omega))
      by_cases last : i + 1 < bytes.length
      · rv_steps 1 code' ex linked [at_, size, index, same, nextIndex (i := i) (by omega),
          values.1, values.2, show ¬bytes.length ≤ i + 1 by omega]
        rw [show testSlice.base + 18#64 = evalEntry + 2854 by decide]
        exact hyp (i := i + 1) (hold.keep (by simp [evalKept, put_apply])) at_ size size2
          (addSigned (k := 1) (by omega)) rfl (by omega) (by omega)
      · rv_steps 1 code' ex linked [at_, size, index, same, nextIndex (i := i) (by omega),
          values.1, values.2, show bytes.length ≤ i + 1 by omega]
        rw [List.drop_eq_nil_of_le (by omega)]
        exact ⟨_, .refl, rfl, hold.keep (by simp [evalKept, put_apply]), by dsimp only; decide,
          by simp [Regs, put_apply, at_, size2]⟩
    · have test := byteZero.trans (decide_eq_false zero)
      have rest : decide (bytes.length = i + 1) = decide (bytes.drop (i + 1) = []) := by
        rw [decide_eq_decide, List.drop_eq_nil_iff]
        omega
      rw [X86.castToBool_some zero, ← rest]
      have ends := X86.lastByte lt small
      by_cases last : bytes.length = i + 1
      · rw [decide_eq_true last] at ends ⊢
        by_cases sign : bytes[i] = 0x80
        · have signed := byteSign.trans (decide_eq_true sign)
          rv_steps 3 code' ex linked [at_, size, index, same, Btcd.RiscV.readByte, byte, test, ends,
            signed, bne]
          rw [decide_eq_true sign]
          exact ⟨_, .refl, rfl, hold.keep (by simp [evalKept, put_apply]), by dsimp only; decide,
            by simp [Regs, put_apply, at_, size2]⟩
        · have signed := byteSign.trans (decide_eq_false sign)
          rv_steps 3 code' ex linked [at_, size, index, same, Btcd.RiscV.readByte, byte, test, ends,
            signed, bne]
          rw [decide_eq_false sign, show testSlice.base + 42#64 = evalEntry + 2878 by decide]
          exact chosenTrue linked (hold.keep (by simp [evalKept, put_apply]))
      · rw [decide_eq_false last] at ends ⊢
        rv_steps 2 code' ex linked [at_, size, index, same, Btcd.RiscV.readByte, byte, test, ends,
          bne]
        rw [Bool.false_and, show testSlice.base + 42#64 = evalEntry + 2878 by decide]
        exact chosenTrue linked (hold.keep (by simp [evalKept, put_apply]))

/-- The copy is tested. An empty copy skips the test. -/
theorem ifDupTest {u : State} (linked : Linked p u.mem) (site : IfDupReady E bytes.length u)
    (first : readLE u.mem (E.sp + 608#64) 8 = data + word bytes.length)
    (small : bytes.length ≤ 520) (can : bytes.length ≠ 0 → Span p.readable data bytes.length)
    (from_ : ShaReply.argument u.mem data (word bytes.length) = bytes) :
    CheckedArrives p u (IfDupChosen E u.mem data bytes.length (castToBool bytes)) := by
  obtain ⟨pc, r, m⟩ := u
  obtain ⟨⟨pcE, hold⟩, regs⟩ := site
  dsimp only at *
  subst pcE
  simp only [Regs, List.forall_mem_cons, first, BitVec.add_sub_cancel] at regs
  by_cases none : bytes.length = 0
  · obtain rfl := List.length_eq_zero_iff.mp none
    exact ⟨_, .refl, rfl, hold, rfl, by simpa [Regs] using ⟨regs.1, regs.2.2.1⟩⟩
  rw [ite_eq_right none]
  refine enterSlice testSlice testCode 0 linked rfl (by decide) fun code ex => ?_
  rv_steps 1 code ex linked [regs] 18
  have start := ifDupLoop (i := 0) (left := bytes.length) (E := E)
    (r := Btcd.RiscV.put (Btcd.RiscV.put r 15 0#64) 14 0#64) linked
    (hold.keep (by simp [evalKept, put_apply])) regs.1 regs.2.1 regs.2.2.1 rfl rfl small (can none)
    from_ (by omega) (by omega)
  rw [List.drop_zero] at start
  exact start

end BtcLean.Impl.ISA.RV64.CoreEval
