import BtcLean.Impl.ISA.SameStore
import BtcLean.Impl.ISA.X86.BooleanTest
import BtcLean.Impl.ISA.X86.InterpreterIfCode

/-!
  # The test of OP_IF and OP_NOTIF on x86-64

  The handler looks for the first byte of the top element that is not zero.
  OP_NOTIF inverts the answer. Both answers lead to a call of popstack, and
  the return address tells them apart.

  Checked claims:
  * The test agrees with the reference function `castToBool`.
  * The rule for minimal operands is not active for the two ECDSA versions
    under consensus flags. For a tapscript it always is.
  * `ifRefused`: a tapscript fails on every other element.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open BtcLean.Script (castToBool castToBool_zero_cons)

set_option maxRecDepth 65536

private def testRaw := isa_region coreAMD64EvalScript 8248 178
private def zeroRaw := isa_region coreAMD64EvalScript 9124 56
private def signRaw := isa_region coreAMD64EvalScript 10978 14
private def tapRaw := isa_region coreAMD64EvalScript 9384 42
private def refusedRaw := isa_region coreAMD64EvalScript 19856 44

private def testCode := testRaw.val
private def zeroCode := zeroRaw.val
private def signCode := signRaw.val
private def tapCode := tapRaw.val
private def refusedCode := refusedRaw.val

private def testPart : Slice := ⟨8248, testCode, _, by decide +kernel, testRaw.property⟩
private def zeroPart : Slice := ⟨9124, zeroCode, _, by decide +kernel, zeroRaw.property⟩
private def signPart : Slice := ⟨10978, signCode, _, by decide +kernel, signRaw.property⟩
private def tapPart : Slice := ⟨9384, tapCode, _, by decide +kernel, tapRaw.property⟩
private def refusedPart : Slice := ⟨19856, refusedCode, _, by decide +kernel, refusedRaw.property⟩

variable {p : Permissions} {m : Memory} {fs sp vec out head data v : Word}
  {r g : Nat → Word} {f : Flags} {count i left : Nat} {bytes : List UInt8} {op : UInt8}
  {bit : Bool}

/-- The value of the new conditional: OP_NOTIF inverts the element. -/
def branchValue (op : UInt8) (bit : Bool) : Bool := if op = 0x64 then !bit else bit

/-- The handler calls popstack. The return address depends on the value of
the new conditional. -/
def Chosen (sp fs : Word) (g : Nat → Word) (m : Memory) (vec : Word) (value : Bool)
    (t : State) : Prop :=
  Calling sp fs g m coreAMD64PopStackBase
    (if value then evalEntry + 8417 else evalEntry + 9152) t ∧ t.regs 7 = vec

/-- The test of the opcode. -/
private theorem opTest (op : UInt8) : (BitVec.zeroExtend 64 (BitVec.truncate 32
    (word op.toNat)) == BitVec.zeroExtend 64 (BitVec.truncate 32 100#64)) =
      decide (op = 0x64) := by
  have small := op.toNat_lt
  rw [Counts.low (n := op.toNat) (by omega), show BitVec.zeroExtend 64 (BitVec.truncate 32 100#64) =
    word 100 by decide, Counts.same (by omega) (by decide), decide_eq_decide, ← UInt8.toNat_inj]
  rfl

/-- The call after the value true. -/
private theorem callTrue (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (hold : r 3 = vec) (kept : ∀ j ∈ calleeSaved, r j = g j) :
    CheckedArrives p ⟨evalEntry + 8409, r, f, m, fs⟩ (Chosen sp fs g m vec true) := by
  refine enterSlice testPart testCode 161 linked rfl (by decide) fun code ex => ?_
  x86_steps 1 code ex room [top, hold]
  exact ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only; decide, rfl,
    by rw [linkSlot_eq]; rfl, by rw [linkSlot_eq]; rfl, by
      rw [calleeSaved_all] at kept ⊢
      simpa [put_apply, hold] using kept⟩, rfl⟩

/-- The value true. -/
private theorem valueTrue (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64) (vecAt : readLE m (sp + 160#64) 8 = vec)
    (hold : r 3 = vec) (kept : ∀ j ∈ calleeSaved, r j = g j) :
    CheckedArrives p ⟨evalEntry + 8402, r, f, m, fs⟩ (Chosen sp fs g m vec true) := by
  refine enterSlice testPart testCode 154 linked rfl (by decide) fun code ex => ?_
  x86_steps 1 code ex room [top, frame, vecAt, hold]
  exact ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only; decide, rfl,
    by rw [linkSlot_eq]; rfl, by rw [linkSlot_eq]; rfl, by
      rw [calleeSaved_all] at kept ⊢
      simpa [put_apply, hold] using kept⟩, rfl⟩

/-- The value false. -/
private theorem valueFalse (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64) (vecAt : readLE m (sp + 160#64) 8 = vec)
    (hold : r 3 = vec) (kept : ∀ j ∈ calleeSaved, r j = g j) :
    CheckedArrives p ⟨evalEntry + 9140, r, f, m, fs⟩ (Chosen sp fs g m vec false) := by
  refine enterSlice zeroPart zeroCode 16 linked rfl (by decide) fun code ex => ?_
  x86_steps 1 code ex room [top, frame, vecAt, hold]
  exact ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only; decide, rfl,
    by rw [linkSlot_eq]; rfl, by rw [linkSlot_eq]; rfl, by
      rw [calleeSaved_all] at kept ⊢
      simpa [put_apply, hold] using kept⟩, rfl⟩

/-- A true element. -/
private theorem chosenTrue (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64) (vecAt : readLE m (sp + 160#64) 8 = vec)
    (code : r 6 = word op.toNat) (hold : r 3 = vec)
    (kept : ∀ j ∈ calleeSaved, r j = g j) :
    CheckedArrives p ⟨evalEntry + 8393, r, f, m, fs⟩
      (Chosen sp fs g m vec (branchValue op true)) := by
  have whole := linked
  refine enterSlice testPart testCode 145 linked rfl (by decide) fun code' ex => ?_
  by_cases notif : op = 0x64
  · have test := (opTest op).trans (decide_eq_true notif)
    x86_steps 1 code' ex room [code, test, ↓reduceIte] 154
    rw [branchValue, ite_eq_left notif]
    exact valueFalse whole room top frame vecAt hold kept
  · have test := (opTest op).trans (decide_eq_false notif)
    x86_steps 1 code' ex room [code, test, Bool.false_eq_true, ↓reduceIte] 154
    rw [branchValue, ite_eq_right notif]
    exact valueTrue whole room top frame vecAt hold kept

/-- A false element. -/
private theorem chosenFalse (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64) (vecAt : readLE m (sp + 160#64) 8 = vec)
    (code : r 6 = word op.toNat) (hold : r 3 = vec)
    (kept : ∀ j ∈ calleeSaved, r j = g j) :
    CheckedArrives p ⟨evalEntry + 9131, r, f, m, fs⟩
      (Chosen sp fs g m vec (branchValue op false)) := by
  have whole := linked
  refine enterSlice zeroPart zeroCode 7 linked rfl (by decide) fun code' ex => ?_
  by_cases notif : op = 0x64
  · have test := (opTest op).trans (decide_eq_true notif)
    x86_steps 1 code' ex room [code, test, ↓reduceIte] 16
    rw [branchValue, ite_eq_left notif]
    exact valueTrue whole room top frame vecAt hold kept
  · have test := (opTest op).trans (decide_eq_false notif)
    x86_steps 1 code' ex room [code, test, Bool.false_eq_true, ↓reduceIte] 16
    rw [branchValue, ite_eq_right notif]
    exact valueFalse whole room top frame vecAt hold kept

/-- An element with nothing but the sign bit is false. -/
private theorem chosenSign (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64) (vecAt : readLE m (sp + 160#64) 8 = vec)
    (code : r 6 = word op.toNat) (hold : r 3 = vec)
    (kept : ∀ j ∈ calleeSaved, r j = g j) :
    CheckedArrives p ⟨evalEntry + 10978, r, f, m, fs⟩
      (Chosen sp fs g m vec (branchValue op false)) := by
  have whole := linked
  refine enterSlice signPart signCode 0 linked rfl (by decide) fun code' ex => ?_
  by_cases notif : op = 0x64
  · have test := (opTest op).trans (decide_eq_true notif)
    x86_steps 2 code' ex room [code, test, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [branchValue, ite_eq_left notif]
    exact callTrue whole room top hold kept
  · have test := (opTest op).trans (decide_eq_false notif)
    x86_steps 1 code' ex room [code, test, Bool.not_false, ↓reduceIte]
    rw [branchValue, ite_eq_right notif]
    exact valueFalse whole room top frame vecAt hold kept

/-- The search for the first byte that is not zero. -/
private theorem ifLoop (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64) (at_ : r 8 = data)
    (size : r 7 = word bytes.length) (index : r 0 = word i) (same : r 2 = word i)
    (code : r 6 = word op.toNat) (hold : r 3 = vec) (kept : ∀ j ∈ calleeSaved, r j = g j)
    (cell : readLE m (sp + 160#64) 8 = vec) (small : bytes.length ≤ 520)
    (can : UserSpan p.readable data bytes.length)
    (from_ : ShaReply.argument m data (word bytes.length) = bytes)
    (more : i + left = bytes.length) (pos : 0 < left) :
    CheckedArrives p ⟨evalEntry + 8359, r, f, m, fs⟩
      (Chosen sp fs g m vec (branchValue op (castToBool (bytes.drop i)))) := by
  have whole := linked
  rw [calleeSaved_all] at kept
  induction left generalizing i r f with
  | zero => omega
  | succ left hyp =>
    have lt : i < bytes.length := by omega
    have byte := slice_byte from_ lt
    have load : UserSpan p.readable (data + word i) 1 := can.field i 1 (by omega)
    refine enterSlice testPart testCode 111 linked rfl (by decide) fun code' ex => ?_
    rw [List.drop_eq_getElem_cons lt]
    by_cases zero : bytes[i] = 0
    · have none : m (data + word i) = 0#8 := byte.trans (by rw [zero]; rfl)
      rw [zero, castToBool_zero_cons]
      x86_steps 1 code' ex room [frame, at_, size, index, same, hold, Btcd.RiscV.readByte, none,
        zeroByte, ↓reduceIte]
      have next : BitVec.zeroExtend 64 (BitVec.truncate 32 (word i + 1#64)) = word (i + 1) := by
        rw [show (1#64 : Word) = word 1 from rfl, Counts.add,
          Counts.low (n := i + 1) (by omega)]
      x86_steps 1 code' ex room [frame, at_, size, index, same, hold, next,
        Counts.value (show i + 1 < 2 ^ 64 by omega),
        Counts.value (show bytes.length < 2 ^ 64 by omega)]
      by_cases last : i + 1 < bytes.length
      · simp only [last, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact hyp (i := i + 1) top frame at_ size rfl rfl code hold kept (by omega) (by omega)
      · simp only [last, decide_false, Bool.not_false, ↓reduceIte]
        rw [List.drop_eq_nil_of_le (by omega)]
        refine enterSlice zeroPart zeroCode 0 whole rfl (by decide) fun code' ex => ?_
        x86_steps 1 code' ex room [frame, hold, store_same cell] 7
        exact chosenFalse whole room top frame cell code hold (by
          rw [calleeSaved_all]
          exact kept)
    · have some : bytes[i].toBitVec ≠ 0#8 := fun eq => zero (UInt8.toBitVec_inj.mp eq)
      have rest : decide (bytes.length = i + 1) = decide (bytes.drop (i + 1) = []) := by
        rw [decide_eq_decide, List.drop_eq_nil_iff]
        omega
      rw [castToBool_some zero, ← rest]
      have kept' : ∀ j ∈ calleeSaved, put (put r 1 (BitVec.zeroExtend 64 bytes[i].toBitVec)) 7
          (word bytes.length + 18446744073709551615#64) j = g j := by
        rw [calleeSaved_all]
        simpa [put_apply] using kept
      have ends := lastByte lt small
      x86_steps 2 code' ex room [frame, at_, size, index, same, hold, Btcd.RiscV.readByte, byte,
        someByte some, store_same cell, ends, Bool.false_eq_true, ↓reduceIte]
      by_cases last : bytes.length = i + 1
      · rw [show decide (bytes.length = i + 1) = true from decide_eq_true last] at ends ⊢
        x86_steps 1 code' ex room [frame, at_, size, index, ends, Bool.not_true,
          Bool.false_eq_true, ↓reduceIte]
        by_cases sign : bytes[i] = 0x80
        · have test := (signByte bytes[i]).trans (decide_eq_true sign)
          x86_steps 1 code' ex room [frame, at_, size, index, test, ↓reduceIte]
          rw [show decide (bytes[i] = 0x80) = true from decide_eq_true sign]
          exact chosenSign whole room top frame cell code hold kept'
        · have test := (signByte bytes[i]).trans (decide_eq_false sign)
          x86_steps 1 code' ex room [frame, at_, size, index, test, Bool.false_eq_true,
            ↓reduceIte] 145
          rw [show decide (bytes[i] = 0x80) = false from decide_eq_false sign]
          exact chosenTrue whole room top frame cell code hold kept'
      · rw [show decide (bytes.length = i + 1) = false from decide_eq_false last] at ends ⊢
        x86_steps 1 code' ex room [frame, at_, size, index, ends, Bool.not_false, ↓reduceIte] 145
        exact chosenTrue whole room top frame cell code hold kept'

/-- The search for the first byte that is not zero starts, unless the element
is empty. -/
private theorem searched (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64) (vecAt : readLE m (sp + 160#64) 8 = vec)
    (code : r 6 = word op.toNat) (at_ : r 8 = data) (size : r 7 = word bytes.length)
    (kept : ∀ j ∈ calleeSaved, put r 3 vec j = g j) (small : bytes.length ≤ 520)
    (can : UserSpan p.readable data bytes.length)
    (from_ : ShaReply.argument m data (word bytes.length) = bytes) :
    CheckedArrives p ⟨evalEntry + 8318, r, f, m, fs⟩
      (Chosen sp fs g m vec (branchValue op (castToBool bytes))) := by
  have whole := linked
  rw [calleeSaved_all] at kept
  refine enterSlice testPart testCode 70 linked rfl (by decide) fun code' ex => ?_
  by_cases none : bytes = []
  · subst none
    have zero : (!word ([] : List UInt8).length == 0#64) = false := by decide
    x86_steps 1 code' ex room [frame, vecAt, size, zero, Bool.false_eq_true, ↓reduceIte]
    x86_steps 1 code' ex room [frame, vecAt] 883
    exact chosenFalse whole room top frame vecAt code rfl (by
      rw [calleeSaved_all]
      simpa [put_apply] using kept)
  · have pos := List.length_pos_of_ne_nil none
    have some : (!word bytes.length == 0#64) = true := by
      rw [show (0#64 : Word) = word 0 from rfl, Counts.same (by omega) (by decide)]
      simp [none]
    x86_steps 1 code' ex room [frame, vecAt, size, some, ↓reduceIte] 111
    rw [← List.drop_zero (l := bytes)]
    exact ifLoop (i := 0) whole room top frame at_ size rfl rfl code rfl (by
      rw [calleeSaved_all]
      simpa [put_apply] using kept) vecAt small can from_ (by omega) pos

/-- The top element is tested, and the handler calls popstack. In a tapscript
the element must be empty or the byte one. -/
theorem ifTest (linked : Linked p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 1840#64) (vecAt : readLE m (sp + 160#64) 8 = vec)
    (version : readLE m (sp + 168#64) 4 = v) (known : v = 0 ∨ v = 1 ∨ v = 3)
    (minimal : v = 3 → bytes = [] ∨ bytes = [1])
    (consensus : readLE m (sp + 104#64) 4 &&& 8192#64 = 0#64)
    (start : r 0 = out) (ended : r 3 = head + 24#64) (code : r 6 = word op.toNat)
    (at_ : head = out + word (24 * count)) (few : count ≤ 8000511)
    (source : UserSpan p.readable head 24) (begin_ : readLE m head 8 = data)
    (end_ : readLE m (head + 8#64) 8 = data + word bytes.length) (small : bytes.length ≤ 520)
    (can : UserSpan p.readable data bytes.length)
    (from_ : ShaReply.argument m data (word bytes.length) = bytes) :
    CheckedArrives p ⟨evalEntry + 8248, r, f, m, fs⟩
      (Chosen sp fs (put r 3 vec) m vec (branchValue op (castToBool bytes))) := by
  have whole := linked
  have s8 : UserSpan p.readable (head + 8#64) 8 := source.field 8 8 (by decide)
  have s0 : UserSpan p.readable head 8 := by simpa using source.field 0 8 (by decide)
  obtain ⟨some, other, -⟩ := end_differs at_ few
  have load (f : Flags) : CheckedArrives p ⟨testPart.base + 70#64, put (put (put r 8 data) 7
      (data + word bytes.length)) 7 (word bytes.length), f, m, fs⟩
      (Chosen sp fs (put r 3 vec) m vec (branchValue op (castToBool bytes))) :=
    searched whole room top frame vecAt code rfl rfl (by
      rw [calleeSaved_all]
      simp [put_apply]) small can from_
  refine enterSlice testPart testCode 0 linked rfl (by decide) fun code' ex => ?_
  rcases known with rfl | rfl | rfl
  · have tap : (BitVec.zeroExtend 64 (BitVec.truncate 32 (0#64 : Word)) ==
        BitVec.zeroExtend 64 (BitVec.truncate 32 3#64)) = false := by decide
    have test : (!BitVec.zeroExtend 64 (BitVec.truncate 32 (0#64 : Word)) ==
        BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)) = true := by decide
    x86_steps 3 code' ex room [frame, vecAt, start, ended, some, begin_, end_, version, tap, test,
      Counts.span, Counts.distance, Bool.false_eq_true, ↓reduceIte] 70
    exact load _
  · have tap : (BitVec.zeroExtend 64 (BitVec.truncate 32 (1#64 : Word)) ==
        BitVec.zeroExtend 64 (BitVec.truncate 32 3#64)) = false := by decide
    have test : (!BitVec.zeroExtend 64 (BitVec.truncate 32 (1#64 : Word)) ==
        BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)) = false := by decide
    have off : (BitVec.zeroExtend 64 (BitVec.truncate 32 (0#64 : Word)) == 0#64) = true := by
      decide
    x86_steps 4 code' ex room [frame, vecAt, start, ended, some, begin_, end_, version, tap, test,
      consensus, off, Counts.span, Counts.distance, Bool.false_eq_true, ↓reduceIte] 70
    exact load _
  · have tap : (BitVec.zeroExtend 64 (BitVec.truncate 32 (3#64 : Word)) ==
        BitVec.zeroExtend 64 (BitVec.truncate 32 3#64)) = true := by decide
    x86_steps 2 code' ex room [frame, vecAt, start, ended, some, begin_, end_, version, tap,
      Counts.span, Counts.distance, Bool.false_eq_true, ↓reduceIte]
    refine enterSlice tapPart tapCode 0 whole rfl (by decide) fun code' ex => ?_
    rcases minimal rfl with rfl | rfl
    · have most : (decide ((word ([] : List UInt8).length).toNat < (1#64).toNat) ||
          word ([] : List UInt8).length == 1#64) = true := by decide
      have none : (!word ([] : List UInt8).length == 1#64) = true := by decide
      x86_steps 2 code' ex room [frame, most, none, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact load _
    · have most : (decide ((word [(1 : UInt8)].length).toNat < (1#64).toNat) ||
          word [(1 : UInt8)].length == 1#64) = true := by decide
      have single : (!word [(1 : UInt8)].length == 1#64) = false := by decide
      have byte : m data = 1#8 := by simpa [word] using slice_byte from_ (i := 0) (by decide)
      have load : UserSpan p.readable data 1 := can
      have one : (!BitVec.zeroExtend 64 1#8 <<< 56 == BitVec.zeroExtend 64 1#8 <<< 56) = false := by
        decide
      x86_steps 4 code' ex room [frame, vecAt, most, single, Btcd.RiscV.readByte, byte, one,
        Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact ifLoop (i := 0) (left := 1) whole room top frame rfl rfl rfl rfl code rfl (by
        rw [calleeSaved_all]
        simp [put_apply]) vecAt small can from_ rfl (by decide)

/-- The comparison with the byte one. -/
private theorem otherByte (x : BitVec 8) (ne : x ≠ 1#8) :
    (!BitVec.zeroExtend 64 x <<< 56 == BitVec.zeroExtend 64 1#8 <<< 56) = true := by
  bv_decide

/-- A tapscript fails if the element is neither empty nor the byte one. -/
theorem ifRefused {err altHi altLo : Word} (linked : Linked p m)
    (room : StackRoom p 65760 1856 0 sp) (top : r 4 = sp) (frame : r 5 = sp + 1840#64)
    (version : readLE m (sp + 168#64) 4 = 3#64) (start : r 0 = out) (ended : r 3 = head + 24#64)
    (at_ : head = out + word (24 * count)) (few : count ≤ 8000511)
    (source : UserSpan p.readable head 24) (begin_ : readLE m head 8 = data)
    (end_ : readLE m (head + 8#64) 8 = data + word bytes.length) (small : bytes.length ≤ 520)
    (can : UserSpan p.readable data bytes.length)
    (from_ : ShaReply.argument m data (word bytes.length) = bytes)
    (nonempty : bytes ≠ []) (wrong : bytes ≠ [1])
    (errAt : readLE m (sp + 152#64) 8 = err) (alt : readLE m (sp + 320#64) 8 = altLo)
    (altEnd : readLE m (sp + 328#64) 8 = altHi) (real : err ≠ 0)
    (write : UserSpan p.writable err 4) :
    CheckedArrives p ⟨evalEntry + 8248, r, f, m, fs⟩
      (FailedAt fs sp (r 12) altHi altLo (storeLE 4 m err 50)) := by
  have whole := linked
  have s8 : UserSpan p.readable (head + 8#64) 8 := source.field 8 8 (by decide)
  have s0 : UserSpan p.readable head 8 := by simpa using source.field 0 8 (by decide)
  obtain ⟨some, other, -⟩ := end_differs at_ few
  have tap : (BitVec.zeroExtend 64 (BitVec.truncate 32 (3#64 : Word)) ==
      BitVec.zeroExtend 64 (BitVec.truncate 32 3#64)) = true := by decide
  have null : (err == 0#64) = false := by simpa using real
  have pos : 0 < bytes.length := List.length_pos_of_ne_nil nonempty
  have fails (q : Nat → Word) (g : Flags) (q4 : q 4 = sp) (q5 : q 5 = sp + 1840#64)
      (q12 : q 12 = r 12) : CheckedArrives p ⟨evalEntry + 19856, q, g, m, fs⟩
        (FailedAt fs sp (r 12) altHi altLo (storeLE 4 m err 50)) := by
    refine enterSlice refusedPart refusedCode 0 whole rfl (by decide) fun code' ex => ?_
    x86_steps 3 code' ex room [q4, q5, errAt, alt, altEnd, null, Bool.false_eq_true, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, q4, q5, q12, rfl, rfl,
      rfl, rfl⟩
  refine enterSlice testPart testCode 0 linked rfl (by decide) fun code' ex => ?_
  x86_steps 2 code' ex room [frame, start, ended, some, begin_, end_, version, tap,
    Counts.span, Counts.distance, Bool.false_eq_true, ↓reduceIte]
  refine enterSlice tapPart tapCode 0 whole rfl (by decide) fun code' ex => ?_
  by_cases more : 1 < bytes.length
  · have most : (decide ((word bytes.length).toNat < (1#64).toNat) ||
        word bytes.length == 1#64) = false := by
      rw [Counts.value (n := bytes.length) (by omega)]
      exact (Counts.upTo (n := bytes.length) (k := 1) (by omega) (by decide)).trans
        (decide_eq_false (by omega))
    x86_steps 1 code' ex room [most, Bool.not_false, ↓reduceIte]
    exact fails _ _ top frame rfl
  obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp (by omega : bytes.length = 1)
  have most : (decide ((word [b].length).toNat < (1#64).toNat) || word [b].length == 1#64) =
      true := by
    change (decide ((word 1).toNat < (1#64).toNat) || word 1 == 1#64) = true
    decide
  have single : (!word [b].length == 1#64) = false := by
    change (!word 1 == 1#64) = false
    decide
  have byte : m data = b.toBitVec := by simpa [word] using slice_byte from_ (i := 0) (by simp)
  have load : UserSpan p.readable data 1 := can
  have bad := otherByte b.toBitVec fun eq => wrong (by
    rw [show b = 1 from UInt8.toBitVec_inj.mp eq])
  x86_steps 3 code' ex room [most, single, Btcd.RiscV.readByte, byte, bad, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte]
  exact fails _ _ top frame rfl

end BtcLean.Impl.ISA.X86.Interpreter
