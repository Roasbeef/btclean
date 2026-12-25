import BtcLean.Impl.ISA.Spend.NumberWide
import BtcLean.Impl.ISA.X86.CheckSigOperand
import BtcLean.Impl.ISA.X86.InterpreterHelperCall
import BtcLean.Impl.ISA.X86.InterpreterPopCode

/-!
  # A stack element as a number on x86-64

  The constructor of `CScriptNum` collects the bytes of an element from the
  lowest to the highest. The highest bit is the sign. The handlers pass the
  largest size, which is four or five, and the rule about the shortest form
  is off.

  Checked claims:
  * For at most five bytes the function stores the Script number of the
    reference as a 64-bit number.
  * It changes only the result and its own stack.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open BtcLean.Script.ScriptNum (littleEndianValue decode)
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {m : Memory} {fs sp vec ptr dst back guard o : Word}
  {r g : Nat → Word} {f : Flags} {bytes : List UInt8} {i limit : Nat}

/-- One byte of a buffer in a register. -/
private theorem byteAt (data : ShaReply.argument m ptr (word bytes.length) = bytes)
    (small : bytes.length ≤ 5) (lt : i < bytes.length) :
    readLE m (ptr + word i) 1 = bytes[i].toBitVec.zeroExtend 64 := by
  have size : (word bytes.length).toNat = bytes.length := Counts.value (by omega)
  have : bytes[i] = UInt8.ofBitVec (m (ptr + word i)) := by
    have eq := List.getElem_of_eq data.symm lt
    rw [eq]
    simp only [ShaReply.argument, List.getElem_ofFn]
  rw [this]
  simp [readLE]

/-- One round of the loop. -/
private theorem numberRound (helpers : StackHelpers p m) (_room : StackRoom p 65760 1856 0 sp)
    (small : bytes.length ≤ 5) (lt : i < bytes.length)
    (base_ : r 8 = ptr) (index : r 0 = word i) (count : r 7 = word bytes.length)
    (so : r 6 = word (littleEndianValue (bytes.take i)))
    (read : UserSpan p.readable ptr bytes.length)
    (data : ShaReply.argument m ptr (word bytes.length) = bytes) :
    CheckedArrives p ⟨coreAMD64ReadNumberBase + 96, r, f, m, fs⟩ (fun t =>
      t.pc = (if i + 1 = bytes.length then coreAMD64ReadNumberBase + 123
        else coreAMD64ReadNumberBase + 96) ∧ t.fsBase = fs ∧ t.mem = m ∧
      t.regs 0 = word (i + 1) ∧ t.regs 6 = word (littleEndianValue (bytes.take (i + 1))) ∧
      ∀ j ∈ [3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 15], t.regs j = r j) := by
  have linked := (helpers .number).1
  have ex := (helpers .number).2
  simp only [Helper.base, Helper.image] at linked ex
  have here : UserSpan p.readable (ptr + word i) 1 := read.field i 1 (by omega)
  have byte := byteAt data small lt
  x86_steps 1 linked ex _room [base_, index, count, so, byte] 123
  have shift : (BitVec.zeroExtend 64 (BitVec.truncate 32 (word i <<< 3))).toNat % 64 = 8 * i := by
    have : i < 5 := by omega
    interval_cases i <;> decide
  have next : word i + 1#64 = word (i + 1) := Counts.add i 1
  have end_ : (word bytes.length == word (i + 1)) = decide (i + 1 = bytes.length) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
    refine ⟨fun eq => ?_, fun eq => by rw [eq]⟩
    have := congrArg BitVec.toNat eq
    rw [Counts.value (by omega), Counts.value (by omega)] at this
    exact this.symm
  refine ⟨by dsimp only; split <;> decide, _, .refl, ?_, rfl, rfl, next, ?_, by simp [put_apply]⟩
  · simp only [next, end_]
    by_cases last : i + 1 = bytes.length <;> simp [last]
  · have length : (bytes.take i).length = i := List.length_take_of_le lt.le
    have := Spend.append_byte_wide (bytes.take i) bytes[i] (by omega)
    rw [length, List.take_concat_get' bytes i lt] at this
    simp only [put_apply, ↓reduceIte, shift]
    exact this

/-- The loop collects all bytes. -/
private theorem numberLoop (helpers : StackHelpers p m) (room : StackRoom p 65760 1856 0 sp)
    (small : bytes.length ≤ 5) (read : UserSpan p.readable ptr bytes.length)
    (data : ShaReply.argument m ptr (word bytes.length) = bytes) :
    ∀ (left i : Nat) {r : Nat → Word} {f : Flags}, i + left + 1 = bytes.length → r 8 = ptr →
    r 0 = word i → r 7 = word bytes.length →
    r 6 = word (littleEndianValue (bytes.take i)) →
    CheckedArrives p ⟨coreAMD64ReadNumberBase + 96, r, f, m, fs⟩ (fun t =>
      t.pc = coreAMD64ReadNumberBase + 123 ∧ t.fsBase = fs ∧ t.mem = m ∧
      t.regs 6 = word (littleEndianValue bytes) ∧
      ∀ j ∈ [3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 15], t.regs j = r j) := by
  intro left
  induction left with
  | zero =>
    intro i r f eq base_ index count so
    obtain ⟨valid, t, path, pc, tls, mem, -, value, same⟩ := numberRound (f := f) (fs := fs) helpers
      room small (by omega) base_ index count so read data
    rw [ite_eq_left (by omega)] at pc
    rw [List.take_of_length_le (by omega)] at value
    exact ⟨valid, t, path, pc, tls, mem, value, same⟩
  | succ left ih =>
    intro i r f eq base_ index count so
    obtain ⟨valid, t, path, pc, tls, mem, index', value, same⟩ := numberRound (f := f) (fs := fs)
      helpers room small (by omega) base_ index count so read data
    rw [ite_eq_right (by omega)] at pc
    obtain ⟨pcT, r1, f1, m1, fs1⟩ := t
    dsimp only at *
    subst pc tls mem
    obtain ⟨-, w, path2, pc, tls, mem, value2, same2⟩ := ih (i + 1) (r := r1) (f := f1) (by omega)
      ((same 8 (by simp)).trans base_) index' ((same 7 (by simp)).trans count) value
    exact ⟨valid, w, path.trans path2, pc, tls, mem, value2, fun j mem =>
      (same2 j mem).trans (same j mem)⟩

/-- The stack slots of the function. -/
def numberSlots : List (Word × Nat) := [(18446744073709551576#64, 32)]

/-- The saved words of the caller. -/
def numberSaved (g : Nat → Word) (guard back : Word) : List (Word × Word) :=
  [(18446744073709551576#64, guard), (18446744073709551584#64, g 3),
    (18446744073709551592#64, g 5), (18446744073709551600#64, g 12),
    (18446744073709551608#64, back)]

/-- The prologue finds the buffer. An empty element is zero. -/
private theorem numberEnter (helpers : StackHelpers p m) (room : StackRoom p 65760 1856 0 sp)
    (top : r 4 = sp + 18446744073709551608#64)
    (link : readLE m (sp + 18446744073709551608#64) 8 = back)
    (guardAt : readLE m (fs + 40#64) 8 = guard) (readGuard : UserSpan p.readable (fs + 40#64) 8)
    (awayGuard : DisjointRead (sp - BitVec.ofNat 64 65760) 67616 (fs + 40#64) 8)
    (result : r 7 = dst) (from_ : r 6 = vec) (minimal : r 2 = 0) (largest : r 1 = word limit)
    (access : UserSpan p.readable vec 16)
    (gap : DisjointRead (sp - BitVec.ofNat 64 65760) 67616 vec 16)
    (first : readLE m vec 8 = ptr) (last : readLE m (vec + 8#64) 8 = ptr + word bytes.length)
    (few : bytes.length ≤ limit) (wide : limit ≤ 5)
    (read : UserSpan p.readable ptr bytes.length)
    (apart : DisjointRead (sp - BitVec.ofNat 64 65760) 67616 ptr bytes.length)
    (data : ShaReply.argument m ptr (word bytes.length) = bytes) :
    CheckedArrives p ⟨coreAMD64ReadNumberBase, r, f, m, fs⟩ (fun t => t.fsBase = fs ∧
      Changes (spots sp numberSlots) m t.mem ∧ Slots t.mem sp (numberSaved r guard back) ∧
      t.regs 4 = sp + 18446744073709551536#64 ∧ t.regs 9 = dst ∧
      (∀ j ∈ [13, 14, 15], t.regs j = r j) ∧
      if bytes = [] then t.pc = coreAMD64ReadNumberBase + 153 ∧ t.regs 6 = 0
      else t.pc = coreAMD64ReadNumberBase + 96 ∧ t.regs 8 = ptr ∧ t.regs 0 = word 0 ∧
        t.regs 7 = word bytes.length ∧ t.regs 6 = word (littleEndianValue (bytes.take 0)) ∧
        ∀ ne : bytes ≠ [], t.regs 10 = (bytes.getLast ne).toBitVec.zeroExtend 64) := by
  have linked := (helpers .number).1
  have ex := (helpers .number).2
  simp only [Helper.base, Helper.image] at linked ex
  rw [show coreAMD64ReadNumberBase = coreAMD64ReadNumberBase + 0 by decide]
  have a8 : UserSpan p.readable (vec + 8#64) 8 := access.field 8 8 (by decide)
  have a0 : UserSpan p.readable vec 8 := by simpa using access.field 0 8 (by decide)
  have g8 := gap.field 8 8 (by decide)
  have g0 : DisjointRead (sp - BitVec.ofNat 64 65760) 67616 vec 8 := fun i lt => gap i (by omega)
  have small : bytes.length ≤ 5 := few.trans wide
  have fits : decide ((word limit).toNat < (word bytes.length).toNat) = false := by
    rw [Counts.value (n := bytes.length) (by omega), Counts.value (n := limit) (by omega)]
    exact decide_eq_false (by omega)
  have off : (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.signExtend 64
      (BitVec.truncate 8 0#64))) == 0#64) = true := by decide
  by_cases empty : bytes = []
  · subst empty
    simp only [List.length_nil, word, BitVec.add_zero] at last fits
    x86_steps 7 linked ex room [top, result, from_, minimal, largest, guardAt, first, last, fits,
      off, StackReads.foreign awayGuard, StackReads.foreign g8, StackReads.foreign g0,
      BitVec.sub_self,
      beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] 153
    x86_steps 1 linked ex room [Bool.false_eq_true, ↓reduceIte] 153
    refine ⟨by dsimp only; decide, _, .refl, rfl, by spot_changes, ?_, rfl, rfl,
      by simp [put_apply], rfl, by simp [put_apply]⟩
    simp only [Slots, numberSaved, List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, List.forall_mem_nil _⟩ <;> x86_norm [link]
  · have some : 0 < bytes.length := List.length_pos_iff.mpr empty
    have differ : (ptr + word bytes.length == ptr) = false :=
      Counts.differ ptr some (by omega)
    have nonzero : (word bytes.length == 0#64) = false := by
      rw [beq_eq_false_iff_ne]
      intro eq
      have := congrArg BitVec.toNat eq
      rw [Counts.value (n := bytes.length) (by omega)] at this
      exact empty (by simpa using this)
    have minus : word bytes.length + 18446744073709551615#64 = word (bytes.length - 1) := by
      obtain ⟨j, eq⟩ : ∃ j, bytes.length = j + 1 := ⟨bytes.length - 1, by omega⟩
      rw [eq, ← Counts.add, BitVec.add_assoc,
        show word 1 + 18446744073709551615#64 = 0 by decide]
      exact BitVec.add_zero _
    have here : UserSpan p.readable (ptr + word (bytes.length - 1)) 1 :=
      read.field (bytes.length - 1) 1 (by omega)
    have byte := byteAt (i := bytes.length - 1) data small (by omega)
    have far : DisjointRead (sp - BitVec.ofNat 64 65760) 67616 (ptr + word (bytes.length - 1)) 1 :=
      apart.field (bytes.length - 1) 1 (by omega)
    x86_steps 7 linked ex room [top, result, from_, minimal, largest, guardAt, first, last, fits,
      off, StackReads.foreign awayGuard, StackReads.foreign g8, StackReads.foreign g0,
      Counts.distance,
      Counts.span, differ, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] 96
    x86_steps 3 linked ex room [nonzero, minus, byte, StackReads.foreign far,
      Bool.false_eq_true, ↓reduceIte] 96
    refine ⟨by dsimp only; decide, _, .refl, rfl, by spot_changes, ?_, rfl, rfl,
      by simp [put_apply], ?_⟩
    · simp only [Slots, numberSaved, List.forall_mem_cons]
      refine ⟨?_, ?_, ?_, ?_, ?_, List.forall_mem_nil _⟩ <;> x86_norm [link]
    · rw [ite_eq_right empty]
      refine ⟨rfl, rfl, ?_, rfl, ?_, fun ne => ?_⟩
      · simp [put_apply, word]
      · simp [put_apply, word, littleEndianValue]
      · rw [List.getLast_eq_getElem]
        rfl

/-- The branch on the sign of the low byte looks at one bit. -/
private theorem signTest (x : BitVec 8) :
    (!decide ((BitVec.truncate 32 (BitVec.signExtend 64 (BitVec.truncate 8
      (BitVec.zeroExtend 64 x)))).toInt < 0)) = decide ((x.zeroExtend 64 : Word) &&& 128 = 0) := by
  rw [← BitVec.msb_eq_toInt]
  bv_decide

/-- The mask of the sign bit is moved to the highest byte. -/
private theorem signShift (pos : 0 < n) (small : n ≤ 5) :
    (word n <<< 3 + 18446744073709551608#64).toNat % 64 = 8 * (n - 1) := by
  interval_cases n <;> decide

/-- The sign bit of the highest byte is taken off, and the number is negated. -/
private theorem numberSign (helpers : StackHelpers p m) (_room : StackRoom p 65760 1856 0 sp)
    (some : bytes ≠ []) (small : bytes.length ≤ 5) (count : r 7 = word bytes.length)
    (value : r 6 = word (littleEndianValue bytes))
    (high : r 10 = (bytes.getLast some).toBitVec.zeroExtend 64) :
    CheckedArrives p ⟨coreAMD64ReadNumberBase + 123, r, f, m, fs⟩ (fun t =>
      t.pc = coreAMD64ReadNumberBase + 153 ∧ t.fsBase = fs ∧ t.mem = m ∧
      t.regs 6 = BitVec.ofInt 64 (decode bytes) ∧
      ∀ j ∈ [4, 9, 13, 14, 15], t.regs j = r j) := by
  have linked := (helpers .number).1
  have ex := (helpers .number).2
  simp only [Helper.base, Helper.image] at linked ex
  have split : bytes = bytes.dropLast ++ [bytes.getLast some] := (List.dropLast_append_getLast
    some).symm
  have pos : 0 < bytes.length := List.length_pos_iff.mpr some
  have length : bytes.dropLast.length = bytes.length - 1 := List.length_dropLast
  have sign := Spend.sign_byte_wide bytes.dropLast (bytes.getLast some) (by omega)
  rw [← split, length] at sign
  generalize bytes.getLast some = b at *
  have test := signTest b.toBitVec
  by_cases plus : (b.toBitVec.zeroExtend 64 : Word) &&& 128 = 0
  · rw [ite_eq_left plus] at sign
    rw [decide_eq_true plus] at test
    x86_steps 1 linked ex _room [count, value, high, test, ↓reduceIte] 153
    exact ⟨by dsimp only; decide, _, .refl, rfl, rfl, rfl, value.trans sign, by simp⟩
  · rw [ite_eq_right plus] at sign
    rw [decide_eq_false plus] at test
    x86_steps 2 linked ex _room [count, value, high, test, Bool.false_eq_true,
      ↓reduceIte] 153
    have shift := signShift pos small
    refine ⟨by dsimp only; decide, _, .refl, rfl, rfl, rfl, ?_, fun j mem => ?_⟩
    · simp only [put_apply, ↓reduceIte, shift]
      exact sign
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl | rfl | rfl <;> rfl

/-- The result is stored, and the epilogue restores the registers. -/
private theorem numberLeave {o v : Word} (helpers : StackHelpers p m)
    (room : StackRoom p 65760 1856 0 sp) (place : Above o 8)
    (top : r 4 = sp + 18446744073709551536#64) (at_ : r 9 = sp + o) (value : r 6 = v)
    (user : back.toNat < 2 ^ 47)
    (guardAt : readLE m (fs + 40#64) 8 = guard) (readGuard : UserSpan p.readable (fs + 40#64) 8)
    (awayGuard : DisjointRead (sp - BitVec.ofNat 64 65760) 67616 (fs + 40#64) 8)
    (saved : Slots m sp (numberSaved g guard back)) (kept : ∀ j ∈ [13, 14, 15], r j = g j) :
    CheckedArrives p ⟨coreAMD64ReadNumberBase + 153, r, f, m, fs⟩ (fun t => t.pc = back ∧
      t.regs 4 = sp ∧ (∀ j ∈ calleeSaved, t.regs j = g j) ∧ t.fsBase = fs ∧
      t.mem = storeLE 8 m (sp + o) v) := by
  have linked := (helpers .number).1
  have ex := (helpers .number).2
  simp only [Helper.base, Helper.image] at linked ex
  have write : UserSpan p.writable (sp + o) 8 := room.store o 8 (by simpa using place.1)
  have keep : Changes [(sp + o, 8)] m (storeLE 8 m (sp + o) v) := storeLE_changes
  have own (z : Word) (part : (z - 18446744073709551576#64).toNat + 8 ≤ 32) :
      readLE (storeLE 8 m (sp + o) v) (sp + z) 8 = readLE m (sp + z) 8 :=
    keep.read (Clear.apart (r := (sp + z, 8)) (List.forall_mem_singleton.mpr
      (((place.2 (18446744073709551576#64, 32) (by simp [helperSlots])).spots.mono
        (Part.offsets part)).symm)))
  have linkOwn : readLE (storeLE 8 m (sp + o) v) (sp + 18446744073709551608#64) 8 =
      readLE m (sp + 18446744073709551608#64) 8 :=
    keep.read (Clear.apart (r := (sp + 18446744073709551608#64, 8)) (List.forall_mem_singleton.mpr
      (place.2 (18446744073709551608#64, 8) (by simp [helperSlots])).spots.symm))
  have guardAt' : readLE (storeLE 8 m (sp + o) v) (fs + 40#64) 8 = guard :=
    (StackReads.foreign awayGuard o (by simpa using place.1)).trans guardAt
  simp only [Slots, numberSaved, List.forall_mem_cons] at saved
  obtain ⟨s0, s1, s2, s3, s4, -⟩ := saved
  replace s0 := (own _ (by decide)).trans s0
  replace s1 := (own _ (by decide)).trans s1
  replace s2 := (own _ (by decide)).trans s2
  replace s3 := (own _ (by decide)).trans s3
  replace s4 := linkOwn.trans s4
  have k13 := kept 13 (by simp)
  have k14 := kept 14 (by simp)
  have k15 := kept 15 (by simp)
  x86_steps 1 linked ex room [top, at_, value]
  generalize storeLE 8 m (sp + o) v = heap at *
  x86_steps 1 linked ex room [top, at_, value, s0, guardAt', BitVec.sub_self, beq_self_eq_true,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  x86_block linked
  simp only [top, BitVec.add_assoc, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd, BitVec.add_zero]
  x86_norm [s1, s2, s3, s4]
  refine ⟨by stack_access room, by stack_access room, by stack_access room, by stack_access room,
    user, trivial, trivial, ?_⟩
  simp [calleeSaved_all, k13, k14, k15]

/-- The function stores the number of at most five bytes. -/
theorem numberBody (helpers : StackHelpers p m) (room : StackRoom p 65760 1856 0 sp)
    (place : Above o 8) (top : r 4 = sp + 18446744073709551608#64) (user : back.toNat < 2 ^ 47)
    (link : readLE m (sp + 18446744073709551608#64) 8 = back)
    (guardAt : readLE m (fs + 40#64) 8 = guard) (readGuard : UserSpan p.readable (fs + 40#64) 8)
    (awayGuard : DisjointRead (sp - BitVec.ofNat 64 65760) 67616 (fs + 40#64) 8)
    (result : r 7 = sp + o) (from_ : r 6 = vec) (minimal : r 2 = 0) (largest : r 1 = word limit)
    (few : bytes.length ≤ limit) (wide : limit ≤ 5)
    (element : CheckSig.Operand p H (sp - BitVec.ofNat 64 65760, 67616) m vec ptr bytes) :
    CheckedArrives p ⟨coreAMD64ReadNumberBase, r, f, m, fs⟩ (fun t => t.pc = back ∧
      t.regs 4 = sp ∧ (∀ j ∈ calleeSaved, t.regs j = r j) ∧ t.fsBase = fs ∧
      ∃ heap, Changes (spots sp numberSlots) m heap ∧
        t.mem = storeLE 8 heap (sp + o) (BitVec.ofInt 64 (decode bytes))) := by
  have small := few.trans wide
  obtain ⟨valid, t, path, tls, keep, saved, top1, dst1, kept1, rest⟩ := numberEnter (f := f)
    helpers room top link guardAt readGuard awayGuard result from_ minimal largest element.read
    element.away.reads element.first element.last few wide element.readData
    element.awayData.reads element.data
  have own : ∀ q ∈ spots sp numberSlots, UserSpan p.writable q.1 q.2 := room.spots (by decide)
  have helpers' := helpers.changes keep own
  have low : sp - BitVec.ofNat 64 65760 + BitVec.ofNat 64 65720 = sp + 18446744073709551576#64 := by
    bv_omega
  have far := awayGuard.storeField 65720 32 (by decide)
  rw [low] at far
  have guardAt' : readLE t.mem (fs + 40#64) 8 = guard :=
    (keep.read (List.forall_mem_singleton.mpr far)).trans guardAt
  obtain ⟨pc1, r1, f1, m1, fs1⟩ := t
  dsimp only at *
  subst tls
  by_cases empty : bytes = []
  · subst empty
    rw [ite_eq_left rfl] at rest
    obtain ⟨rfl, value⟩ := rest
    obtain ⟨-, w, path2, pc, top2, kept2, tls, mem⟩ := numberLeave (v := 0) helpers' room place
      top1 dst1 value user guardAt' readGuard awayGuard saved kept1
    exact ⟨valid, w, path.trans path2, pc, top2, kept2, tls, _, keep, mem⟩
  · rw [ite_eq_right empty] at rest
    obtain ⟨rfl, base_, index, count, so, high⟩ := rest
    have some : 0 < bytes.length := List.length_pos_iff.mpr empty
    have clear := element.awayData.reads.storeField 65720 32 (by decide)
    rw [low] at clear
    replace clear : Clear (spots sp numberSlots) ptr bytes.length :=
      List.forall_mem_singleton.mpr clear
    have data : ShaReply.argument m1 ptr (word bytes.length) = bytes :=
      (keep.argument (by rwa [Counts.value (by omega)])).trans element.data
    obtain ⟨-, w, path2, pc, tls, mem, value, same⟩ := numberLoop (f := f1) (fs := _) helpers' room
      small element.readData data (bytes.length - 1) 0 (by omega) base_ index count so
    obtain ⟨pc2, r2, f2, m2, fs2⟩ := w
    dsimp only at *
    subst pc tls mem
    obtain ⟨-, w, path3, pc, tls, mem, value3, same3⟩ := numberSign (f := f2) (fs := _) helpers'
      room empty small ((same 7 (by simp)).trans count) value
      ((same 10 (by simp)).trans (high empty))
    obtain ⟨pc3, r3, f3, m3, fs3⟩ := w
    dsimp only at *
    subst pc tls mem
    obtain ⟨-, w, path4, pc, top2, kept2, tls, mem⟩ := numberLeave (f := f3) helpers' room place
      ((same3 4 (by simp)).trans ((same 4 (by simp)).trans top1))
      ((same3 9 (by simp)).trans ((same 9 (by simp)).trans dst1)) value3 user guardAt' readGuard
      awayGuard saved fun j mem => by
        have : j ∈ [4, 9, 13, 14, 15] ∧ j ∈ [3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 15] :=
          (by decide : ∀ j ∈ [13, 14, 15], j ∈ [4, 9, 13, 14, 15] ∧
            j ∈ [3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 15]) j mem
        exact (same3 j this.1).trans ((same j this.2).trans (kept1 j mem))
    exact ⟨valid, w, ((path.trans path2).trans path3).trans path4, pc, top2, kept2, tls, _, keep,
      mem⟩

end BtcLean.Impl.ISA.X86.Interpreter
