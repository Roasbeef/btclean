import BtcLean.Impl.ISA.EvalImages
import BtcLean.Impl.ISA.QuadEqual
import BtcLean.Impl.ISA.X86.CoreTaprootPieces
import BtcLean.Impl.ISA.X86.InterpreterForms
import BtcLean.Impl.ISA.X86.WitnessProgramDigestCode

/-!
  # The annex blocks of x86-64 VerifyWitnessProgram

  Checked claims:
  * The last of two or more items is an annex if it starts with the byte 0x50.
  * The annex is hashed with its length in a context in the frame, and the
    digest goes into the execution data.
  * The two flags of the annex are set, and the number of the other items
    chooses the key path or the script path.
-/

namespace BtcLean.Impl.ISA.X86.CoreTaproot

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig hiding Linked
open StackBlock (spots)
open Witness (Linked programEntry)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {fs sp src ptr row : Word} {r : Nat → Word} {f : Flags}
  {n len : Nat} {bytes : List UInt8}

/-- An item starts with 0x50 if its first byte in memory is 0x50. -/
theorem headByte (data : ShaReply.argument m ptr (word len) = bytes) (small : len < 2 ^ 64) :
    bytes.head? = some 0x50 ↔ 0 < len ∧ (readLE m ptr 1).truncate 8 = 0x50#8 := by
  have value : (word len).toNat = len := by
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
  have first : (readLE m ptr 1).truncate 8 = m ptr := by simp [readLE]
  rw [first, ← data]
  rcases len with _ | len
  · simp [ShaReply.argument, word]
  · have get : (ShaReply.argument m ptr (word (len + 1))).head? =
        some (UInt8.ofBitVec (m ptr)) := by
      rw [List.head?_eq_getElem?, ShaReply.argument, List.getElem?_ofFn, dite_eq_left (by omega)]
      simp [word]
    rw [get, Option.some.injEq, ← UInt8.toBitVec_inj]
    simp

/-- A fill with doublewords changes only its span. -/
theorem fill_changes {a v : Word} {count : Nat} :
    Changes [(a, 4 * count)] m (repeatDword m a count v) := fun x out =>
  repeatDword_outside m a v x count (out _ (List.mem_singleton_self _))

/-- The last of `n + 2` items is an annex if it starts with 0x50. -/
theorem lastItem (linked : Linked p m) (room : StackRoom p 67808 744 0 sp)
    (frame : r 5 = sp + 720#64) (few : n + 2 ≤ 2048)
    (count : readLE m (sp + 32#64) 8 = word (n + 2)) (total : r 0 = word (24 * (n + 2)))
    (rows : r 14 = src) (at_ : row = src + word (24 * (n + 1))) (read : UserSpan p.readable row 16)
    (first : readLE m row 8 = ptr) (last : readLE m (row + 8#64) 8 = ptr + word len)
    (small : len < 2 ^ 32) (source : UserSpan p.readable ptr len) :
    CheckedArrives p ⟨programEntry + 1328, r, f, m, fs⟩ (fun t =>
      t.pc = (if 0 < len ∧ (readLE m ptr 1).truncate 8 = 0x50#8 then programEntry + 1926
        else programEntry + 1379) ∧
      t.fsBase = fs ∧ t.regs 0 = 0 ∧ t.regs 12 = row ∧
      (∀ j, j ≠ 0 → j ≠ 2 → j ≠ 12 → t.regs j = r j) ∧ t.mem = m) := by
  have ex := (linkedPiece linked .items).2
  replace linked := (linkedPiece linked .items).1
  simp only [Piece.image] at linked ex
  rw [show programEntry + 1328 = Piece.items.base + 0 by decide]
  have some : (word (n + 2) == 0#64) = false := by
    refine beq_false_of_ne fun h => ?_
    have := congrArg BitVec.toNat h
    simp only [word, BitVec.toNat_ofNat] at this
    omega
  have more : (word (24 * (n + 2)) == 24#64) = false := by
    refine beq_false_of_ne fun h => ?_
    have := congrArg BitVec.toNat h
    simp only [word, BitVec.toNat_ofNat] at this
    omega
  have place : src + (word (24 * (n + 2)) + 18446744073709551592#64) = row := by
    rw [at_, show 24 * (n + 2) = 24 * (n + 1) + 24 by ring, ← Counts.add, BitVec.add_assoc,
      show (word 24 + 18446744073709551592#64 : Word) = 0#64 by decide, BitVec.add_zero]
  have next : src + (word (24 * (n + 2)) + 18446744073709551600#64) = row + 8#64 := by
    rw [← place, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have r0 : UserSpan p.readable row 8 := read.head 8 (by decide)
  have r8 : UserSpan p.readable (row + 8#64) 8 := read.at_ 8 8 (by decide)
  x86_steps 3 linked ex room [frame, count, total, rows, some, more, place, next, first, last,
    Bool.false_eq_true, ↓reduceIte]
  by_cases none : len = 0
  · subst none
    simp only [word, BitVec.add_zero, beq_self_eq_true, ↓reduceIte, Nat.lt_irrefl, false_and]
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, rfl, rfl,
      fun j zero two last => by simp [put_apply, zero, two, last], rfl⟩
  have full : (ptr + word len == ptr) = false := by
    refine beq_false_of_ne fun h => ?_
    have := congrArg BitVec.toNat ((BitVec.add_right_inj ptr).mp
      (h.trans (BitVec.add_zero ptr).symm))
    simp only [word, BitVec.toNat_ofNat] at this
    omega
  simp only [full, Bool.false_eq_true, ↓reduceIte, show 0 < len by omega, true_and]
  have one : UserSpan p.readable ptr 1 := source.head 1 (by omega)
  have mark (v : Word) : (v <<< 56 == BitVec.zeroExtend 64 80#8 <<< 56) =
      decide (v.truncate 8 = 0x50#8) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
    bv_decide
  x86_steps 1 linked ex room [BitVec.zero_add, mark]
  by_cases is : (readLE m ptr 1).truncate 8 = 0x50#8
  · simp only [is, decide_true, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, rfl, rfl,
      fun j zero two last => by simp [put_apply, zero, two, last], rfl⟩
  · simp only [is, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, rfl, rfl,
      fun j zero two last => by simp [put_apply, zero, two, last], rfl⟩

/-- The number of items goes down by one, and the hash of the annex begins. -/
theorem annexBegin (linked : Linked p m) (room : StackRoom p 67808 744 0 sp) (top : r 4 = sp)
    (df : (r dfSlot).getLsbD 0 = false) (frame : r 5 = sp + 720#64)
    (count : readLE m (sp + 32#64) 8 = word (n + 1)) :
    CheckedArrives p ⟨programEntry + 1926, r, f, m, fs⟩ (fun t => ∃ heap,
      Calling sp fs r heap coreAMD64Sha256CtorBase (programEntry + 1972) t ∧
      t.regs 7 = sp + 416#64 ∧
      Changes (spots sp [(24#64, 8), (32#64, 8), (416#64, 104)]) m heap ∧
      Cells heap sp [(24#64, 8, sp + 416#64), (32#64, 8, word n)]) := by
  have whole := linked
  have ex := (linkedPiece linked .annex).2
  replace linked := (linkedPiece linked .annex).1
  simp only [Piece.image] at linked ex
  rw [show programEntry + 1926 = Piece.annex.base + 0 by decide]
  have less : word (n + 1) + 18446744073709551615#64 = word n := by
    rw [← Counts.add, BitVec.add_assoc, show (word 1 + 18446744073709551615#64 : Word) = 0#64 by
      decide, BitVec.add_zero]
  have fill : UserSpan p.writable (sp + 416#64) 104 := room.store _ _ (by decide)
  x86_block linked 22
  x86_norm [top, frame, count, less]
  refine and_assoc.mpr ⟨by stack_access room, store_next linked ex (by stack_access room)
    fun linked => ?_⟩
  x86_block linked 24
  x86_norm [frame]
  refine ⟨fill, ?_⟩
  rw [ite_eq_left ⟨df, fill.1⟩]
  have size : (BitVec.zeroExtend 64 (BitVec.truncate 32 26#64)).toNat = 26 := by decide
  have zero : BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) = 0#64 := by decide
  simp only [size, zero]
  have keep : Changes (spots sp [(32#64, 8), (416#64, 104)]) m
      (repeatDword (storeLE 8 m (sp + 32#64) (word n)) (sp + 416#64) 26 0#64) :=
    ((storeLE_changes (n := 8)).mono (by simp [spots])).trans (fill_changes.mono (by simp [spots]))
  have count : readLE (repeatDword (storeLE 8 m (sp + 32#64) (word n)) (sp + 416#64) 26 0#64)
      (sp + 32#64) 8 = word n :=
    ((fill_changes (count := 26)).read (.single (SlotsApart.spots (sp := sp)
      (r := (416#64, 104)) (s := (32#64, 8)) (by decide)).reads)).trans (StackReads.eight ..)
  refine enterPiece .annex 24 (whole.slots room keep (by decide)) (by decide) fun linked ex => ?_
  simp only [Piece.image] at linked ex
  generalize repeatDword (storeLE 8 m (sp + 32#64) (word n)) (sp + 416#64) 26 0#64 = heap at *
  x86_steps 2 linked ex room [top, frame]
  refine ⟨by dsimp only; decide, _, .refl, storeLE 8 heap (sp + 24#64) (sp + 416#64),
    ⟨by dsimp only; decide, rfl, by rw [linkSlot_eq]; rfl, by rw [linkSlot_eq]; rfl,
      by simp [calleeSaved, put_apply]⟩, rfl, ?_, ?_⟩
  · exact (keep.mono (by simp [spots])).trans ((storeLE_changes (n := 8)).mono (by simp [spots]))
  · simp only [Cells, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
      and_true]
    stack_reads
    exact ⟨trivial, count⟩

/-- The hash takes in the length of the annex. -/
theorem annexCount (linked : Linked p m) (room : StackRoom p 67808 744 0 sp) (top : r 4 = sp)
    (frame : r 5 = sp + 720#64) (ctx : readLE m (sp + 24#64) 8 = sp + 416#64) (at_ : r 12 = row)
    (read : UserSpan p.readable row 16) (first : readLE m row 8 = ptr)
    (last : readLE m (row + 8#64) 8 = ptr + word len) :
    CheckedArrives p ⟨programEntry + 1972, r, f, m, fs⟩ (fun t =>
      Calling sp fs r m coreAMD64WriteCompactSizeBase (programEntry + 1993) t ∧
      t.regs 7 = sp + 416#64 ∧ t.regs 6 = word len) := by
  have ex := (linkedPiece linked .annex).2
  replace linked := (linkedPiece linked .annex).1
  simp only [Piece.image] at linked ex
  rw [show programEntry + 1972 = Piece.annex.base + 46 by decide]
  have r0 : UserSpan p.readable row 8 := read.head 8 (by decide)
  have r8 : UserSpan p.readable (row + 8#64) 8 := read.at_ 8 8 (by decide)
  x86_steps 1 linked ex room [top, frame, ctx, at_, first, last, Counts.distance]
  exact ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only; decide, rfl,
    by rw [linkSlot_eq]; rfl, by rw [linkSlot_eq]; rfl, by simp [calleeSaved, put_apply]⟩, rfl,
    rfl⟩

/-- The hash takes in the annex. -/
theorem annexWrite (linked : Linked p m) (room : StackRoom p 67808 744 0 sp) (top : r 4 = sp)
    (frame : r 5 = sp + 720#64) (ctx : readLE m (sp + 24#64) 8 = sp + 416#64) (at_ : r 12 = row)
    (read : UserSpan p.readable row 16) (first : readLE m row 8 = ptr)
    (last : readLE m (row + 8#64) 8 = ptr + word len) (some : 0 < len) (small : len < 2 ^ 32) :
    CheckedArrives p ⟨programEntry + 1993, r, f, m, fs⟩ (fun t =>
      Calling sp fs r m coreAMD64Sha256WriteBase (programEntry + 2025) t ∧
      t.regs 7 = sp + 416#64 ∧ t.regs 6 = ptr ∧ t.regs 2 = word len) := by
  have ex := (linkedPiece linked .annex).2
  replace linked := (linkedPiece linked .annex).1
  simp only [Piece.image] at linked ex
  rw [show programEntry + 1993 = Piece.annex.base + 67 by decide]
  have r0 : UserSpan p.readable row 8 := read.head 8 (by decide)
  have r8 : UserSpan p.readable (row + 8#64) 8 := read.at_ 8 8 (by decide)
  have full : (ptr + word len == ptr) = false := by
    refine beq_false_of_ne fun h => ?_
    have := congrArg BitVec.toNat ((BitVec.add_right_inj ptr).mp
      (h.trans (BitVec.add_zero ptr).symm))
    simp only [word, BitVec.toNat_ofNat] at this
    omega
  x86_steps 2 linked ex room [top, frame, ctx, at_, first, last, full, Counts.distance,
    Bool.false_eq_true, ↓reduceIte]
  exact ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only; decide, rfl,
    by rw [linkSlot_eq]; rfl, by rw [linkSlot_eq]; rfl, by simp [calleeSaved, put_apply]⟩, rfl,
    rfl, rfl⟩

/-- The digest goes into the frame. -/
theorem annexFinish (linked : Linked p m) (room : StackRoom p 67808 744 0 sp) (top : r 4 = sp)
    (df : (r dfSlot).getLsbD 0 = false) (frame : r 5 = sp + 720#64)
    (ctx : readLE m (sp + 24#64) 8 = sp + 416#64) :
    CheckedArrives p ⟨programEntry + 2025, r, f, m, fs⟩ (fun t => ∃ heap,
      Calling sp fs r heap coreAMD64Sha256FinalizeBase (programEntry + 2060) t ∧
      t.regs 7 = sp + 416#64 ∧ t.regs 6 = sp + 176#64 ∧
      Changes (spots sp [(176#64, 32)]) m heap) := by
  have whole := linked
  have ex := (linkedPiece linked .annex).2
  replace linked := (linkedPiece linked .annex).1
  simp only [Piece.image] at linked ex
  rw [show programEntry + 2025 = Piece.annex.base + 99 by decide]
  have fill : UserSpan p.writable (sp + 176#64) 32 := room.store _ _ (by decide)
  x86_steps 1 linked ex room [top, frame, ctx] 113
  x86_block linked 115
  x86_norm [frame]
  refine ⟨fill, ?_⟩
  rw [ite_eq_left ⟨df, fill.1⟩]
  have size : (BitVec.zeroExtend 64 (BitVec.truncate 32 8#64)).toNat = 8 := by decide
  have zero : BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) = 0#64 := by decide
  simp only [size, zero]
  have keep : Changes (spots sp [(176#64, 32)]) m (repeatDword m (sp + 176#64) 8 0#64) :=
    fill_changes.mono (by simp [spots])
  have ctx : readLE (repeatDword m (sp + 176#64) 8 0#64) (sp + 24#64) 8 = sp + 416#64 :=
    ((fill_changes (count := 8)).read (.single (SlotsApart.spots (sp := sp)
      (r := (176#64, 32)) (s := (24#64, 8)) (by decide)).reads)).trans ctx
  refine enterPiece .annex 115 (whole.slots room keep (by decide)) (by decide) fun linked ex => ?_
  simp only [Piece.image] at linked ex
  generalize repeatDword m (sp + 176#64) 8 0#64 = heap at *
  x86_steps 1 linked ex room [top, frame, ctx]
  exact ⟨by dsimp only; decide, _, .refl, heap, ⟨by dsimp only; decide, rfl,
    by rw [linkSlot_eq]; rfl, by rw [linkSlot_eq]; rfl, by simp [calleeSaved, put_apply]⟩, rfl,
    rfl, keep⟩

/-- The digest is copied into the execution data. -/
theorem annexKeep (linked : Linked p m) (room : StackRoom p 67808 744 0 sp)
    (frame : r 5 = sp + 720#64) :
    CheckedArrives p ⟨programEntry + 2060, r, f, m, fs⟩ (fun t =>
      t.pc = programEntry + 1379 ∧ t.fsBase = fs ∧ t.regs 0 = 1 ∧
      (∀ j, j ≠ 0 → j < 22 → t.regs j = r j) ∧ Changes (spots sp [(570#64, 32)]) m t.mem ∧
      ShaReply.argument t.mem (sp + 570#64) 32 = ShaReply.argument m (sp + 176#64) 32) := by
  have ex := (linkedPiece linked .annex).2
  replace linked := (linkedPiece linked .annex).1
  simp only [Piece.image] at linked ex
  rw [show programEntry + 2060 = Piece.annex.base + 134 by decide]
  have even : (sp + 176#64).toNat % 16 = 0 := room.vector 176 (by decide)
  have even' : (sp + 192#64).toNat % 16 = 0 := room.vector 192 (by decide)
  x86_aligned linked 169
  x86_norm [frame]
  refine ⟨⟨even, by stack_access room⟩, even, ⟨even', by stack_access room⟩, even',
    vector_next linked ex (by stack_access room) fun linked => ?_⟩
  x86_steps 2 linked ex room [frame]
  refine ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, rfl, fun j zero low => ?_,
    by dsimp only; spot_changes, argument_quad.mpr fun i lt => ?_⟩
  · have : j ≠ 22 ∧ j ≠ 23 ∧ j ≠ 24 ∧ j ≠ 25 := by omega
    simp [put_apply, zero, this]
  · interval_cases i <;>
      simp only [word, Nat.reduceMul, BitVec.add_zero, BitVec.add_assoc, BitVec.reduceAdd] <;>
      stack_reads

/-- The two flags of the annex are set. One other item leads to the key path
and more lead to the script path. -/
theorem marks (linked : Linked p m) (room : StackRoom p 67808 744 0 sp)
    (frame : r 5 = sp + 720#64) (few : n < 2 ^ 32) (count : readLE m (sp + 32#64) 8 = word n) :
    CheckedArrives p ⟨programEntry + 1379, r, f, m, fs⟩ (fun t =>
      t.pc = (if n = 1 then programEntry + 1481 else programEntry + 1402) ∧ t.fsBase = fs ∧
      t.regs = r ∧ t.mem = storeLE 1 (storeLE 1 m (sp + 569#64) (r 0)) (sp + 568#64) 1) := by
  have ex := (linkedPiece linked .items).2
  replace linked := (linkedPiece linked .items).1
  simp only [Piece.image] at linked ex
  rw [show programEntry + 1379 = Piece.items.base + 51 by decide]
  have same : (word n == 1#64) = decide (n = 1) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
    refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
    have := congrArg BitVec.toNat h
    simp only [word, BitVec.toNat_ofNat] at this
    omega
  x86_steps 3 linked ex room [frame, count, same]
  by_cases one : n = 1
  · simp only [one, decide_true, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, rfl, rfl⟩
  · simp only [one, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.CoreTaproot
