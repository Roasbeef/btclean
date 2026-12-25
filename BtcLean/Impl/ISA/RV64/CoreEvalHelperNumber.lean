import BtcLean.Impl.ISA.RV64.CoreEvalHelperCall
import BtcLean.Impl.ISA.RV64.CoreEvalMultiPieces
import BtcLean.Impl.ISA.RV64.CoreOperand
import BtcLean.Impl.ISA.Spend.NumberWide

/-!
  # A stack element as a number on RV64

  The constructor of `CScriptNum` collects the bytes of an element from the
  lowest to the highest. The highest bit is the sign. The handlers pass the
  largest size, which is four or five, and the rule about the shortest form
  is off.

  Checked claims:
  * For at most five bytes the function stores the Script number of the
    reference as a 64-bit number.
  * It changes only the result and its own stack.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put put_apply DisjointRead)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (saved)
open CoreSpend
open BtcLean.Script.ScriptNum (littleEndianValue decode)
open StackBlock (spots)
open X86 (StackReads.foreign StackReads.beyond Slots)
open Multi

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {m : Memory}
  {sp vec ptr dst back cell guard o : Word} {r g : Nat → Word} {bytes : List UInt8}
  {i n limit : Nat}

/-- One byte of a buffer in a register. -/
private theorem byteAt (data : ShaReply.argument m ptr (word bytes.length) = bytes)
    (small : bytes.length ≤ 5) (lt : i < bytes.length) :
    readLE m (ptr + word i) 1 = bytes[i].toBitVec.zeroExtend 64 := by
  have size : (word bytes.length).toNat = bytes.length := X86.Counts.value (by omega)
  have : bytes[i] = UInt8.ofBitVec (m (ptr + word i)) := by
    have eq := List.getElem_of_eq data.symm lt
    rw [eq]
    simp only [ShaReply.argument, List.getElem_ofFn]
  rw [this]
  simp [readLE]

/-- The registers that the loop does not change. -/
def numberKept : List Nat :=
  [2, 3, 4, 6, 8, 9, 10, 11, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]

/-- One round of the loop. -/
private theorem numberRound (helpers : StackHelpers p m)
    (small : bytes.length ≤ 5) (lt : i < bytes.length)
    (at_ : r 15 = ptr + word i) (shift : r 13 = word (8 * i))
    (end_ : r 11 = ptr + word bytes.length)
    (so : r 12 = word (littleEndianValue (bytes.take i)))
    (read : Span p.readable ptr bytes.length)
    (data : ShaReply.argument m ptr (word bytes.length) = bytes) :
    CheckedArrives p ⟨coreRV64ReadNumberBase + 68, r, m⟩ (fun t =>
      t.pc = (if i + 1 = bytes.length then coreRV64ReadNumberBase + 86
        else coreRV64ReadNumberBase + 68) ∧ t.mem = m ∧ t.regs 15 = ptr + word (i + 1) ∧
      t.regs 13 = word (8 * (i + 1)) ∧
      t.regs 12 = word (littleEndianValue (bytes.take (i + 1))) ∧
      ∀ j ∈ numberKept, t.regs j = r j) := by
  have linked := (helpers .number).1
  have ex := (helpers .number).2
  simp only [Helper.base, Helper.image] at linked ex
  have here : DataAccess p.readable (ptr + word i) 1 :=
    ⟨Nat.mod_one _, read.field i 1 (by omega)⟩
  have byte := byteAt data small lt
  have next : ptr + word i + 1#64 = ptr + word (i + 1) := by
    rw [BitVec.add_assoc]
    exact congrArg (ptr + ·) (X86.Counts.add i 1)
  rv_steps 1 linked ex linked [at_, shift, end_, so, byte, next]
  have bits : BitVec.toNat (word (8 * i) &&& 63#64) = 8 * i := by
    have : i < 5 := by omega
    interval_cases i <;> decide
  have more : BitVec.signExtend 64 (BitVec.truncate 32 (word (8 * i) + 8#64)) =
      word (8 * (i + 1)) := by
    have : i < 5 := by omega
    interval_cases i <;> decide
  refine ⟨_, .refl, ?_, rfl, rfl, more, ?_, by simp [numberKept, put_apply]⟩
  · dsimp only
    by_cases last : i + 1 = bytes.length
    · simp [last]
    · have differ : (ptr + word (i + 1) != ptr + word bytes.length) = true := by
        rw [bne_iff_ne]
        intro eq
        have := congrArg BitVec.toNat (BitVec.add_right_inj _ |>.mp eq)
        rw [X86.Counts.value (by omega), X86.Counts.value (by omega)] at this
        exact last this
      rw [ite_eq_left differ, ite_eq_right last]
  · have length : (bytes.take i).length = i := List.length_take_of_le lt.le
    have := Spend.append_byte_wide (bytes.take i) bytes[i] (by omega)
    rw [length, List.take_concat_get' bytes i lt] at this
    simp only [put_apply, Nat.reduceEqDiff, ↓reduceIte, bits]
    exact this

/-- The loop collects all bytes. -/
private theorem numberLoop (helpers : StackHelpers p m)
    (small : bytes.length ≤ 5) (read : Span p.readable ptr bytes.length)
    (data : ShaReply.argument m ptr (word bytes.length) = bytes) :
    ∀ (left i : Nat) {r : Nat → Word}, i + left + 1 = bytes.length → r 15 = ptr + word i →
    r 13 = word (8 * i) → r 11 = ptr + word bytes.length →
    r 12 = word (littleEndianValue (bytes.take i)) →
    CheckedArrives p ⟨coreRV64ReadNumberBase + 68, r, m⟩ (fun t =>
      t.pc = coreRV64ReadNumberBase + 86 ∧ t.mem = m ∧
      t.regs 12 = word (littleEndianValue bytes) ∧ ∀ j ∈ numberKept, t.regs j = r j) := by
  intro left
  induction left with
  | zero =>
    intro i r eq at_ shift end_ so
    obtain ⟨t, path, pc, mem, -, -, value, same⟩ := numberRound helpers small (by omega) at_ shift
      end_ so read data
    rw [ite_eq_left (by omega)] at pc
    rw [List.take_of_length_le (by omega)] at value
    exact ⟨t, path, pc, mem, value, same⟩
  | succ left ih =>
    intro i r eq at_ shift end_ so
    obtain ⟨t, path, pc, mem, at', shift', value, same⟩ := numberRound helpers small (by omega) at_
      shift end_ so read data
    rw [ite_eq_right (by omega)] at pc
    obtain ⟨pcT, r1, m1⟩ := t
    dsimp only at *
    subst pc mem
    obtain ⟨w, path2, pc, mem, value2, same2⟩ := ih (i + 1) (r := r1) (by omega) at' shift'
      ((same 11 (by decide)).trans end_) value
    exact ⟨w, path.trans path2, pc, mem, value2, fun j mem => (same2 j mem).trans (same j mem)⟩

/-- The stack slots of the function. -/
def numberSlots : List (Word × Nat) := [(18446744073709551576#64, 40)]

/-- The saved words of the caller. -/
def numberSaved (g : Nat → Word) (guard back : Word) : List (Word × Word) :=
  [(18446744073709551576#64, guard), (18446744073709551584#64, g 18),
    (18446744073709551592#64, g 9), (18446744073709551600#64, g 8),
    (18446744073709551608#64, back)]

/-- The registers that hold a value of the caller until the epilogue. -/
def numberHeld : List Nat := [3, 4, 19, 20, 21, 22, 23, 24, 25, 26, 27]

/-- The table entry of the stack guard, relative to the function. -/
private theorem numberGuard : coreRV64ReadNumberBase + 7531866#64 = guardSlot := by decide

/-- The prologue finds the buffer. An empty element is zero. -/
private theorem numberEnter (helpers : StackHelpers p m) (room' : Room p 65776 1744 0 sp)
    (seen : GuardSeen p m (sp - BitVec.ofNat 64 65776) 67520 cell guard)
    (top : r 2 = sp) (link : r 1 = back) (result : r 10 = dst) (from_ : r 11 = vec)
    (minimal : r 12 = 0) (largest : r 13 = word limit)
    (access : Span p.readable vec 16) (level : vec.toNat % 8 = 0)
    (gap : DisjointRead (sp - BitVec.ofNat 64 65776) 67520 vec 16)
    (first : readLE m vec 8 = ptr) (last : readLE m (vec + 8#64) 8 = ptr + word bytes.length)
    (few : bytes.length ≤ limit) (wide : limit ≤ 5)
    (read : Span p.readable ptr bytes.length)
    (apart : DisjointRead (sp - BitVec.ofNat 64 65776) 67520 ptr bytes.length)
    (data : ShaReply.argument m ptr (word bytes.length) = bytes) :
    CheckedArrives p ⟨coreRV64ReadNumberBase, r, m⟩ (fun t =>
      Changes (spots sp numberSlots) m t.mem ∧ Slots t.mem sp (numberSaved r guard back) ∧
      t.regs 2 = sp + 18446744073709551536#64 ∧ t.regs 6 = cell ∧ t.regs 10 = dst ∧
      (∀ j ∈ numberHeld, t.regs j = r j) ∧
      if bytes = [] then t.pc = coreRV64ReadNumberBase + 120 ∧ t.regs 12 = 0
      else t.pc = coreRV64ReadNumberBase + 68 ∧ t.regs 15 = ptr + word 0 ∧
        t.regs 13 = word (8 * 0) ∧ t.regs 11 = ptr + word bytes.length ∧
        t.regs 16 = word bytes.length ∧
        t.regs 12 = word (littleEndianValue (bytes.take 0)) ∧
        ∀ ne : bytes ≠ [], t.regs 17 = (bytes.getLast ne).toBitVec.zeroExtend 64) := by
  have linked := (helpers .number).1
  have ex := (helpers .number).2
  simp only [Helper.base, Helper.image] at linked ex
  rw [show coreRV64ReadNumberBase = coreRV64ReadNumberBase + 0 by decide]
  have g1 := seen.slotRead
  have g2 := seen.read
  have a8 := field_access access level 8#64 8 (by decide) (by decide)
  have a0 := first_access access level 8 (by decide) (by decide)
  have g8 := gap.field 8 8 (by decide)
  have g0 : DisjointRead (sp - BitVec.ofNat 64 65776) 67520 vec 8 := fun i lt => gap i (by omega)
  have small : bytes.length ≤ 5 := few.trans wide
  have fits : decide ((word limit).toNat < (word bytes.length).toNat) = false := by
    rw [X86.Counts.value (n := bytes.length) (by omega), X86.Counts.value (n := limit) (by omega)]
    exact decide_eq_false (by omega)
  by_cases empty : bytes = []
  · subst empty
    simp only [List.length_nil, word, BitVec.add_zero] at last
    replace fits : decide ((word limit).toNat < 0) = false := by simp
    rv_steps 9 linked ex room' [top, link, result, from_, minimal, largest, numberGuard, first,
      last, fits, seen.slot, seen.value, StackReads.foreign seen.slotGap,
      StackReads.foreign seen.gap, StackReads.foreign g8, StackReads.foreign g0, BitVec.sub_self,
      beq_self_eq_true] 120
    refine ⟨_, .refl, by slot_changes, ?_, rfl, rfl, result, by simp [numberHeld, put_apply], rfl,
      rfl⟩
    simp only [Slots, numberSaved, List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, List.forall_mem_nil _⟩ <;> rv_norm [link]
  · have some : 0 < bytes.length := List.length_pos_iff.mpr empty
    have differ : (ptr + word bytes.length == ptr) = false := X86.Counts.differ ptr some (by omega)
    rv_steps 7 linked ex room' [top, link, result, from_, minimal, largest, numberGuard, first,
      last, fits, seen.slot, seen.value, StackReads.foreign seen.slotGap,
      StackReads.foreign seen.gap, StackReads.foreign g8, StackReads.foreign g0,
      X86.Counts.distance, beq_self_eq_true, differ] 120
    have minus : ptr + word bytes.length + 18446744073709551615#64 =
        ptr + word (bytes.length - 1) := by
      obtain ⟨j, eq⟩ : ∃ j, bytes.length = j + 1 := ⟨bytes.length - 1, by omega⟩
      rw [eq, ← X86.Counts.add, BitVec.add_assoc, BitVec.add_assoc,
        show word 1 + 18446744073709551615#64 = 0 by decide]
      exact congrArg (ptr + ·) (BitVec.add_zero _)
    simp only [BitVec.add_assoc] at minus
    have here : DataAccess p.readable (ptr + word (bytes.length - 1)) 1 :=
      ⟨Nat.mod_one _, read.field (bytes.length - 1) 1 (by omega)⟩
    have byte := byteAt (i := bytes.length - 1) data small (by omega)
    have far : DisjointRead (sp - BitVec.ofNat 64 65776) 67520 (ptr + word (bytes.length - 1)) 1 :=
      apart.field (bytes.length - 1) 1 (by omega)
    have nonzero : (word bytes.length == 0#64) = false := by
      rw [show (0#64 : Word) = word 0 from rfl, X86.Counts.same (by omega) (by decide)]
      simpa using empty
    rv_steps 4 linked ex room' [differ, minus, byte, StackReads.foreign far, nonzero] 68
    refine ⟨_, .refl, by slot_changes, ?_, rfl, rfl, result, by simp [numberHeld, put_apply], ?_⟩
    · simp only [Slots, numberSaved, List.forall_mem_cons]
      refine ⟨?_, ?_, ?_, ?_, ?_, List.forall_mem_nil _⟩ <;> rv_norm [link]
    · rw [ite_eq_right empty]
      refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, fun ne => ?_⟩
      · simp [put_apply, word, littleEndianValue]
      · rw [List.getLast_eq_getElem]
        rfl

/-- The mask of the sign bit is moved to the highest byte. -/
private theorem signShift (pos : 0 < n) (small : n ≤ 5) :
    ((word n + 18446744073709551615#64) <<< 3 &&& 63#64).toNat = 8 * (n - 1) := by
  interval_cases n <;> decide

/-- The branch on the sign of the low byte looks at one bit. -/
private theorem signTest (x : BitVec 8) :
    decide ((0#64 : Word).toInt ≤ (BitVec.signExtend 64 ((BitVec.truncate 32 (BitVec.signExtend 64
      (BitVec.truncate 32 (BitVec.zeroExtend 64 x) <<< 24))).sshiftRight 24) : Word).toInt) =
      decide ((x.zeroExtend 64 : Word) &&& 128 = 0) := by
  have (y : Word) : decide ((0#64 : Word).toInt ≤ y.toInt) = !y.msb := by
    rw [BitVec.msb_eq_toInt, ← decide_not]
    exact decide_eq_decide.mpr (by simp)
  rw [this]
  bv_decide

/-- The sign bit of the highest byte is taken off, and the number is negated. -/
private theorem numberSign (helpers : StackHelpers p m)
    (some : bytes ≠ []) (small : bytes.length ≤ 5) (count : r 16 = word bytes.length)
    (value : r 12 = word (littleEndianValue bytes))
    (high : r 17 = (bytes.getLast some).toBitVec.zeroExtend 64) :
    CheckedArrives p ⟨coreRV64ReadNumberBase + 86, r, m⟩ (fun t =>
      t.pc = coreRV64ReadNumberBase + 120 ∧ t.mem = m ∧
      t.regs 12 = BitVec.ofInt 64 (decode bytes) ∧
      ∀ j ∈ 2 :: 6 :: 10 :: numberHeld, t.regs j = r j) := by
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
    rv_steps 1 linked ex linked [count, value, high, test] 120
    refine ⟨_, .refl, rfl, rfl, value.trans sign, by simp [numberHeld, put_apply]⟩
  · rw [ite_eq_right plus] at sign
    rw [decide_eq_false plus] at test
    rv_steps 2 linked ex linked [count, value, high, test] 120
    refine ⟨_, .refl, rfl, rfl, ?_, fun j mem => ?_⟩
    rotate_left
    · have : j ≠ 12 ∧ j ≠ 15 ∧ j ≠ 16 ∧ j ≠ 17 :=
        (by decide : ∀ j ∈ 2 :: 6 :: 10 :: numberHeld, j ≠ 12 ∧ j ≠ 15 ∧ j ≠ 16 ∧ j ≠ 17) j mem
      simp only [put_apply, this, Nat.reduceEqDiff, ↓reduceIte]
    have shift := signShift pos small
    simp only [put_apply, Nat.reduceEqDiff, ↓reduceIte, shift]
    rw [← sign]
    exact congrArg (fun x => -(word (littleEndianValue bytes) &&& x)) BitVec.xor_allOnes

/-- The result is stored, and the epilogue restores the registers. -/
private theorem numberLeave {v : Word} (helpers : StackHelpers p m)
    (room' : Room p 65776 1744 0 sp) (place : Above o 8) (levelPlace : o.toNat % 8 = 0)
    (seen : GuardSeen p m (sp - BitVec.ofNat 64 65776) 67520 cell guard)
    (top : r 2 = sp + 18446744073709551536#64) (at_ : r 10 = sp + o) (value : r 12 = v)
    (cell_ : r 6 = cell) (even : back.toNat % 2 = 0)
    (saves : Slots m sp (numberSaved g guard back)) (kept : ∀ j ∈ numberHeld, r j = g j)
    (top' : g 2 = sp) :
    CheckedArrives p ⟨coreRV64ReadNumberBase + 120, r, m⟩ (fun t => t.pc = back ∧
      (∀ j ∈ 2 :: saved, t.regs j = g j) ∧ t.mem = storeLE 8 m (sp + o) v) := by
  have linked := (helpers .number).1
  have ex := (helpers .number).2
  simp only [Helper.base, Helper.image] at linked ex
  have write : DataAccess p.writable (sp + o) 8 := room'.store o 8 (by simpa using place.1)
    ⟨by decide, levelPlace⟩
  have g2 := seen.read
  have keep : Changes [(sp + o, 8)] m (storeLE 8 m (sp + o) v) := storeLE_changes
  have own (z : Word) (part : (z - 18446744073709551576#64).toNat + 8 ≤ 40) :
      readLE (storeLE 8 m (sp + o) v) (sp + z) 8 = readLE m (sp + z) 8 :=
    keep.read (Clear.apart (r := (sp + z, 8)) (List.forall_mem_singleton.mpr
      (((place.2 (18446744073709551576#64, 40) (by simp [helperSlots])).spots.mono
        (Part.offsets part)).symm)))
  have guardAt : readLE (storeLE 8 m (sp + o) v) cell 8 = guard :=
    (StackReads.foreign seen.gap o (by simpa using place.1)).trans seen.value
  simp only [Slots, numberSaved, List.forall_mem_cons] at saves
  obtain ⟨s0, s1, s2, s3, s4, -⟩ := saves
  replace s0 := (own _ (by decide)).trans s0
  replace s1 := (own _ (by decide)).trans s1
  replace s2 := (own _ (by decide)).trans s2
  replace s3 := (own _ (by decide)).trans s3
  replace s4 := (own _ (by decide)).trans s4
  rv_steps 1 linked ex room' [top, at_, value, cell_]
  generalize storeLE 8 m (sp + o) v = heap at *
  rv_steps 2 linked ex room' [top, at_, cell_, s0, s1, s2, s3, s4, guardAt, bne,
    beq_self_eq_true]
  refine ⟨_, .refl, even_link even, ?_, rfl⟩
  simp only [numberHeld, List.forall_mem_cons] at kept
  simp [saved, put_apply, *]

/-- The function stores the number of at most five bytes. -/
theorem numberBody (helpers : StackHelpers p m) (room' : Room p 65776 1744 0 sp)
    (seen : GuardSeen p m (sp - BitVec.ofNat 64 65776) 67520 cell guard) (place : Above o 8)
    (levelPlace : o.toNat % 8 = 0) (top : r 2 = sp) (link : r 1 = back)
    (even : back.toNat % 2 = 0) (result : r 10 = sp + o) (from_ : r 11 = vec)
    (minimal : r 12 = 0) (largest : r 13 = word limit) (few : bytes.length ≤ limit)
    (wide : limit ≤ 5)
    (element : Operand p H (sp - BitVec.ofNat 64 65776, 67520) m vec ptr bytes) :
    CheckedArrives p ⟨coreRV64ReadNumberBase, r, m⟩ (fun t => t.pc = back ∧
      (∀ j ∈ 2 :: saved, t.regs j = r j) ∧
      ∃ heap, Changes (spots sp numberSlots) m heap ∧
        t.mem = storeLE 8 heap (sp + o) (BitVec.ofInt 64 (decode bytes))) := by
  have small := few.trans wide
  obtain ⟨t, path, keep, saves, top1, cell1, dst1, kept1, rest⟩ := numberEnter helpers room' seen
    top link result from_ minimal largest element.read element.even element.away.reads
    element.first element.last few wide element.readData element.awayData.reads element.data
  have own : ∀ q ∈ spots sp numberSlots, Span p.writable q.1 q.2 := room'.spots (by decide)
  have helpers' := helpers.changes keep own
  have part : ∀ q ∈ spots sp numberSlots, Part q (sp - BitVec.ofNat 64 65776, 67520) := by
    refine List.forall_mem_singleton.mpr ?_
    have fit : (65736#64 : Word).toNat + 40 ≤ 67520 := by decide
    have := Part.at_ (s := (sp - BitVec.ofNat 64 65776, 67520)) (65736#64) 40 fit
    rwa [show sp - BitVec.ofNat 64 65776 + 65736#64 = sp + 18446744073709551576#64 by
      bv_omega] at this
  have seen' := seen.step keep part .refl
  obtain ⟨pc1, r1, m1⟩ := t
  dsimp only at *
  by_cases empty : bytes = []
  · subst empty
    rw [ite_eq_left rfl] at rest
    obtain ⟨rfl, value⟩ := rest
    obtain ⟨w, path2, pc, kept2, mem⟩ := numberLeave (v := 0) helpers' room' place levelPlace seen'
      top1 dst1 value cell1 even saves kept1 top
    exact ⟨w, path.trans path2, pc, kept2, _, keep, mem⟩
  · rw [ite_eq_right empty] at rest
    obtain ⟨rfl, at_, shift, end_, count, so, high⟩ := rest
    have clear : Clear (spots sp numberSlots) ptr bytes.length :=
      Clear.apart (r := (ptr, bytes.length)) fun q mem => element.awayData.mono (part q mem)
    have data : ShaReply.argument m1 ptr (word bytes.length) = bytes :=
      (keep.argument (by rwa [X86.Counts.value (by omega)])).trans element.data
    have some : 0 < bytes.length := List.length_pos_iff.mpr empty
    obtain ⟨w, path2, pc, mem, value, same⟩ := numberLoop helpers' small element.readData data
      (bytes.length - 1) 0 (by omega) at_ shift end_ so
    obtain ⟨pc2, r2, m2⟩ := w
    dsimp only at *
    subst pc mem
    obtain ⟨w, path3, pc, mem, value3, same3⟩ := numberSign helpers' empty small
      ((same 16 (by decide)).trans count) value ((same 17 (by decide)).trans (high empty))
    obtain ⟨pc3, r3, m3⟩ := w
    dsimp only at *
    subst pc mem
    have both {j : Nat} (h1 : j ∈ 2 :: 6 :: 10 :: numberHeld) (h2 : j ∈ numberKept) :
        r3 j = r1 j := (same3 j h1).trans (same j h2)
    obtain ⟨w, path4, pc, kept2, mem⟩ := numberLeave helpers' room' place levelPlace seen'
      ((both (by decide) (by decide)).trans top1) ((both (by decide) (by decide)).trans dst1)
      value3 ((both (by decide) (by decide)).trans cell1) even saves (fun j mem => by
        have : j ∈ 2 :: 6 :: 10 :: numberHeld ∧ j ∈ numberKept :=
          (by decide : ∀ j ∈ numberHeld, j ∈ 2 :: 6 :: 10 :: numberHeld ∧ j ∈ numberKept) j mem
        exact (both this.1 this.2).trans (kept1 j mem)) top
    exact ⟨w, ((path.trans path2).trans path3).trans path4, pc, kept2, _, keep, mem⟩

end BtcLean.Impl.ISA.RV64.CoreEval
