import BtcLean.Impl.ISA.RV64.CoreEvalDupCode
import BtcLean.Impl.ISA.RV64.CoreEvalPopCode
import BtcLean.Impl.ISA.RV64.CoreEvalSlice
import BtcLean.Impl.ISA.RV64.CoreEvalTruth

/-!
  # The test of OP_IF and OP_NOTIF on RV64

  The handler looks for the first byte of the top element that is not zero.
  OP_NOTIF inverts the answer. Both answers lead to a call of popstack, and
  the return address tells them apart.

  Checked claims:
  * `ifTest`: the test agrees with the reference function `castToBool`. The
    rule for minimal operands is not active for the two ECDSA versions under
    consensus flags.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE put put_apply)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (castToBool castToBool_zero_cons)
open CoreSpend

set_option maxRecDepth 65536

private def testRaw := isa_region coreRV64EvalScript 11194 118
private def zeroRaw := isa_region coreRV64EvalScript 12338 26

private def testCode := testRaw.val
private def zeroCode := zeroRaw.val

private def testSlice : Slice := ⟨11194, testCode, by decide +kernel, _, by decide +kernel,
  testRaw.property⟩
private def zeroSlice : Slice := ⟨12338, zeroCode, by decide +kernel, _, by decide +kernel,
  zeroRaw.property⟩

variable {p : Permissions} {m : Memory} {sp vec out head data v flags : Word}
  {r g : Nat → Word} {count i left : Nat} {bytes : List UInt8} {op : UInt8} {bit : Bool}

/-- The value of the new conditional: OP_NOTIF inverts the element. -/
def branchValue (op : UInt8) (bit : Bool) : Bool := if op = 0x64 then !bit else bit

/-- The handler calls popstack. The return address depends on the value of
the new conditional. -/
def Chosen (g : Nat → Word) (m : Memory) (vec : Word) (value : Bool) (t : State) : Prop :=
  t.pc = popEntry ∧ t.regs 1 = (if value then evalEntry + 11302 else evalEntry + 12352) ∧
    t.regs 10 = vec ∧ (∀ j ∈ evalKept, t.regs j = g j) ∧ t.mem = m

/-- The test of the opcode. -/
private theorem opTest (op : UInt8) : (word op.toNat == 100#64) = decide (op = 0x64) := by
  have small := op.toNat_lt
  rw [show (100#64 : Word) = word 100 from rfl, X86.Counts.same (by omega) (by decide),
    decide_eq_decide, ← UInt8.toNat_inj]
  rfl

/-- A true element. -/
private theorem chosenTrue (linked : Linked p m) (code : r 11 = word op.toNat) (vecAt : r 9 = vec)
    (kept : ∀ j ∈ evalKept, r j = g j) :
    CheckedArrives p ⟨evalEntry + 11288, r, m⟩ (Chosen g m vec (branchValue op true)) := by
  refine enterSlice testSlice testCode 94 linked rfl (by decide) fun code' ex => ?_
  by_cases notif : op = 0x64
  · have test := (opTest op).trans (decide_eq_true notif)
    rv_steps 1 code' ex linked [code, test, vecAt]
    refine enterSlice zeroSlice zeroCode 10 linked rfl (by decide) fun code' ex => ?_
    rv_steps 1 code' ex linked [vecAt]
    rw [branchValue, ite_eq_left notif]
    exact ⟨_, .refl, by dsimp only; decide, rfl, rfl, by simpa [evalKept, put_apply] using kept,
      rfl⟩
  · have test := (opTest op).trans (decide_eq_false notif)
    rv_steps 2 code' ex linked [code, test, vecAt]
    rw [branchValue, ite_eq_right notif]
    exact ⟨_, .refl, by dsimp only; decide, rfl, rfl, by simpa [evalKept, put_apply] using kept,
      rfl⟩

/-- A false element. -/
private theorem chosenFalse (linked : Linked p m) (code : r 11 = word op.toNat) (vecAt : r 9 = vec)
    (kept : ∀ j ∈ evalKept, r j = g j) :
    CheckedArrives p ⟨evalEntry + 12338, r, m⟩ (Chosen g m vec (branchValue op false)) := by
  refine enterSlice zeroSlice zeroCode 0 linked rfl (by decide) fun code' ex => ?_
  by_cases notif : op = 0x64
  · have test := (opTest op).trans (decide_eq_true notif)
    rv_steps 1 code' ex linked [code, test, vecAt]
    refine enterSlice testSlice testCode 104 linked rfl (by decide) fun code' ex => ?_
    rv_steps 1 code' ex linked [vecAt]
    rw [branchValue, ite_eq_left notif]
    exact ⟨_, .refl, by dsimp only; decide, rfl, rfl, by simpa [evalKept, put_apply] using kept,
      rfl⟩
  · have test := (opTest op).trans (decide_eq_false notif)
    rv_steps 2 code' ex linked [code, test, vecAt]
    rw [branchValue, ite_eq_right notif]
    exact ⟨_, .refl, by dsimp only; decide, rfl, rfl, by simpa [evalKept, put_apply] using kept,
      rfl⟩

/-- The search for the first byte that is not zero. -/
private theorem ifLoop (linked : Linked p m) (at_ : r 10 = data)
    (size : r 13 = word bytes.length) (index : r 15 = word i) (same : r 14 = word i)
    (code : r 11 = word op.toNat) (vecAt : r 9 = vec) (kept : ∀ j ∈ evalKept, r j = g j)
    (small : bytes.length ≤ 520) (can : Span p.readable data bytes.length)
    (from_ : ShaReply.argument m data (word bytes.length) = bytes)
    (more : i + left = bytes.length) (pos : 0 < left) :
    CheckedArrives p ⟨evalEntry + 11264, r, m⟩
      (Chosen g m vec (branchValue op (castToBool (bytes.drop i)))) := by
  induction left generalizing i r with
  | zero => omega
  | succ left hyp =>
    have lt : i < bytes.length := by omega
    have byte := slice_byte from_ lt
    have load : DataAccess p.readable (data + word i) 1 :=
      ⟨Nat.mod_one _, can.field i 1 (by omega)⟩
    refine enterSlice testSlice testCode 70 linked rfl (by decide) fun code' ex => ?_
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
        rw [show testSlice.base + 70#64 = evalEntry + 11264 by decide]
        exact hyp (i := i + 1) at_ size (addSigned (k := 1) (by omega)) rfl code vecAt
          (by simpa [evalKept, put_apply] using kept) (by omega) (by omega)
      · rv_steps 1 code' ex linked [at_, size, index, same, nextIndex (i := i) (by omega),
          values.1, values.2, show bytes.length ≤ i + 1 by omega]
        rw [List.drop_eq_nil_of_le (by omega),
          show testSlice.base + 1144#64 = evalEntry + 12338 by decide]
        exact chosenFalse linked code vecAt (by simpa [evalKept, put_apply] using kept)
    · have test := byteZero.trans (decide_eq_false zero)
      have rest : decide (bytes.length = i + 1) = decide (bytes.drop (i + 1) = []) := by
        rw [decide_eq_decide, List.drop_eq_nil_iff]
        omega
      rw [X86.castToBool_some zero, ← rest]
      have ends := BEq.comm.trans (X86.lastByte lt small)
      by_cases last : bytes.length = i + 1
      · rw [decide_eq_true last] at ends ⊢
        by_cases sign : bytes[i] = 0x80
        · have signed := byteSign.trans (decide_eq_true sign)
          rv_steps 3 code' ex linked [at_, size, index, same, Btcd.RiscV.readByte, byte, test, ends,
            signed, bne]
          rw [decide_eq_true sign, show testSlice.base + 1144#64 = evalEntry + 12338 by decide]
          exact chosenFalse linked code vecAt (by simpa [evalKept, put_apply] using kept)
        · have signed := byteSign.trans (decide_eq_false sign)
          rv_steps 3 code' ex linked [at_, size, index, same, Btcd.RiscV.readByte, byte, test, ends,
            signed, bne]
          rw [decide_eq_false sign, show testSlice.base + 94#64 = evalEntry + 11288 by decide]
          exact chosenTrue linked code vecAt (by simpa [evalKept, put_apply] using kept)
      · rw [decide_eq_false last] at ends ⊢
        rv_steps 2 code' ex linked [at_, size, index, same, Btcd.RiscV.readByte, byte, test, ends,
          bne]
        rw [Bool.false_and, show testSlice.base + 94#64 = evalEntry + 11288 by decide]
        exact chosenTrue linked code vecAt (by simpa [evalKept, put_apply] using kept)

/-- The top element is tested, and the handler calls popstack. -/
theorem ifTest (linked : Linked p m) (room : Room p 65776 1744 0 sp) (top : r 2 = sp)
    (version : r 21 = v) (old : v = 0 ∨ v = 1)
    (flagsAt : readLE m (sp + 56#64) 8 = flags) (consensus : flags >>> 13 &&& 1#64 = 0#64)
    (start : r 13 = out) (ended : r 26 = head + 24#64) (code : r 11 = word op.toNat)
    (vecAt : r 9 = vec) (at_ : head = out + word (24 * count)) (few : count ≤ 2047)
    (source : Span p.readable head 24) (even : head.toNat % 8 = 0)
    (begin_ : readLE m head 8 = data)
    (end_ : readLE m (head + 8#64) 8 = data + word bytes.length) (small : bytes.length ≤ 520)
    (can : Span p.readable data bytes.length)
    (from_ : ShaReply.argument m data (word bytes.length) = bytes) :
    CheckedArrives p ⟨evalEntry + 11194, r, m⟩
      (Chosen r m vec (branchValue op (castToBool bytes))) := by
  have s8 := field_access source even 8#64 8 (by decide) (by decide)
  have s0 := first_access source even 8 (by decide) (by decide)
  obtain ⟨some, -, -⟩ := end_differs at_ few
  have scan {q : Nat → Word} (r10 : q 10 = data) (r13 : q 13 = word bytes.length)
      (r11 : q 11 = word op.toNat) (r9 : q 9 = vec) (kept : ∀ j ∈ evalKept, q j = r j) :
      CheckedArrives p ⟨testSlice.base + 50#64, q, m⟩
        (Chosen r m vec (branchValue op (castToBool bytes))) := by
    refine enterSlice testSlice testCode 50 linked rfl rfl fun code' ex => ?_
    by_cases none : bytes = []
    · subst none
      have zero : (word ([] : List UInt8).length == 0#64) = true := by decide
      rv_steps 2 code' ex linked [r13, zero, bne]
      rw [show testSlice.base + 1144#64 = evalEntry + 12338 by decide]
      exact chosenFalse linked r11 r9 (by simpa [evalKept, put_apply] using kept)
    · have pos := List.length_pos_of_ne_nil none
      have full : (word bytes.length == 0#64) = false := by
        rw [show (0#64 : Word) = word 0 from rfl, X86.Counts.same (by omega) (by decide)]
        simp [none]
      rv_steps 1 code' ex linked [r13, full, bne]
      rw [show testSlice.base + 70#64 = evalEntry + 11264 by decide,
        show castToBool bytes = castToBool (bytes.drop 0) by rw [List.drop_zero]]
      exact ifLoop (i := 0) (left := bytes.length) linked r10 r13 rfl rfl r11 r9
        (by simpa [evalKept, put_apply] using kept) small can from_ (by omega) pos
  refine enterSlice testSlice testCode 0 linked rfl (by decide) fun code' ex => ?_
  rcases old with rfl | rfl
  · rv_steps 3 code' ex room [start, ended, some, bne, begin_, end_, version, X86.Counts.distance,
      show ((0#64 : Word) == 3#64) = false by decide,
      show ((0#64 : Word) == 1#64) = false by decide] 50
    exact scan rfl rfl code vecAt (by simp [evalKept, put_apply])
  · rv_steps 4 code' ex room [top, start, ended, some, bne, begin_, end_, version, flagsAt,
      consensus, X86.Counts.distance, show ((1#64 : Word) == 3#64) = false by decide,
      beq_self_eq_true] 50
    exact scan rfl rfl code vecAt (by simp [evalKept, put_apply])

end BtcLean.Impl.ISA.RV64.CoreEval
