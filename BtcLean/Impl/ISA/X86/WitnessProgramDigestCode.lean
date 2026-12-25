import BtcLean.Impl.ISA.HeapScriptTake
import BtcLean.Impl.ISA.QuadEqual
import BtcLean.Impl.ISA.X86.AlignedLoad
import BtcLean.Impl.ISA.X86.WitnessProgramLeaveCode

/-!
  # The hash of the witness script on x86-64

  Checked claims:
  * The copy of the script moves into its object.
-/

namespace BtcLean.Impl.ISA.X86.Witness

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig hiding Linked
open Program
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {fs sp q object data checker flags err : Word} {n cap : Nat}
  {r : Nat → Word} {f : Flags}

/-- The vector moves and the size field cover the object. -/
private theorem objectTaken : ∃ done, Taken m (storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 (storeLE 4
    (storeLE 8 (storeLE 8 (storeLE 8 (storeLE 8 m (sp + 144#64) 0#64) (sp + 152#64) 0#64)
      (sp + 112#64) (readLE m (sp + 144#64) 8)) (sp + 120#64) (readLE m (sp + 152#64) 8))
        (sp + 140#64) (((readLE m (sp + 172#64) 4).truncate 32).zeroExtend 64)) (sp + 124#64)
          (readLE m (sp + 156#64) 8)) (sp + 132#64) (readLE m (sp + 164#64) 8)) (sp + 160#64)
            0#64) (sp + 168#64) 0#64) (sp + 112#64) (sp + 144#64) 32 done ∧ ∀ j < 32, done j := by
  have step {mid : Memory} {done : Nat → Prop} (o w : Nat) (small : w ≤ 8) (fit : o + w ≤ 32)
      (h : Taken m mid (sp + 112#64) (sp + 144#64) 32 done) := h.move small fit (by decide)
  have c1 := step (mid := storeLE 8 (storeLE 8 m (sp + 144#64) 0#64) (sp + 152#64) 0#64)
    0 8 (by decide) (by decide) .start
  have c2 := step 8 8 (by decide) (by decide) c1
  have c3 := step 28 4 (by decide) (by decide) c2
  have c4 := step 12 8 (by decide) (by decide) c3
  have c5 := step 20 8 (by decide) (by decide) c4
  have gap (o : Word) (h : SlotsApart (o, 8) (112#64, 32)) :
      Apart (sp + o, 8) (sp + 112#64, 32) :=
    SlotsApart.spots (r := (o, 8)) (s := (112#64, 32)) h
  have all := (c5.skip (v := 0#64) (gap 160#64 (by decide))).skip (v := 0#64)
    (gap 168#64 (by decide))
  have every : ∀ j < 32, ((((False ∨ 0 ≤ j ∧ j < 0 + 8) ∨ 8 ≤ j ∧ j < 8 + 8) ∨
      28 ≤ j ∧ j < 28 + 4) ∨ 12 ≤ j ∧ j < 12 + 8) ∨ 20 ≤ j ∧ j < 20 + 8 := fun j lt => by omega
  have found : ∃ done, Taken m _ (sp + 112#64) (sp + 144#64) 32 done ∧ ∀ j < 32, done j :=
    ⟨_, all, every⟩
  simp only [word, BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero] at found ⊢
  have half : ((readLE m (sp + 172#64) 4).truncate 32).zeroExtend 64 = readLE m (sp + 172#64) 4 :=
    readLE_half ..
  rw [half]
  exact found

/-- The copy moves into the script object, and the hash of the script
begins. -/
theorem itemMove (linked : Linked p m) (room : StackRoom p 67808 744 0 sp) (top : r 4 = sp)
    (frame : r 5 = sp + 720#64) :
    CheckedArrives p ⟨programEntry + 765, r, f, m, fs⟩ (fun t => ∃ heap done,
      Calling sp fs (put r 15 (sp + 304#64)) heap EvalImages.coreAMD64Sha256CtorBase
        (programEntry + 840) t ∧ t.regs 7 = sp + 304#64 ∧
      Changes (spots sp [(112#64, 32), (144#64, 32)]) m heap ∧
      Taken m heap (sp + 112#64) (sp + 144#64) 32 done ∧ ∀ j < 32, done j) := by
  have whole := linked
  have ex := (linkedPiece linked .move).2
  replace linked := (linkedPiece linked .move).1
  simp only [Piece.image] at linked ex
  rw [show programEntry + 765 = Piece.move.base + 28 by decide]
  have even : (sp + 144#64).toNat % 16 = 0 := room.vector 144 (by decide)
  x86_aligned linked 44
  x86_norm [top, frame]
  refine ⟨by stack_access room, ⟨even, by stack_access room⟩, even, ?_⟩
  x86_steps 5 linked ex room [top, frame]
  simp only [Nat.reduceMul, Nat.reduceAdd]
  refine enterPiece .digest 0 (whole.slots (os := [(112#64, 32), (144#64, 32)]) room
    (by spot_changes) (by decide)) (by decide) fun linked ex => ?_
  simp only [Piece.image] at linked ex
  x86_steps 1 linked ex room [top, frame]
  obtain ⟨done, taken, every⟩ := objectTaken (m := m) (sp := sp)
  exact ⟨by dsimp only; decide, _, .refl, _, done, ⟨by dsimp only; decide, rfl,
    by rw [linkSlot_eq]; rfl, by rw [linkSlot_eq]; rfl, by simp [calleeSaved, put_apply]⟩, rfl,
    by spot_changes, taken, every⟩

/-- The hash takes in the whole script. -/
theorem digestWrite (linked : Linked p m) (room : StackRoom p 67808 744 0 sp) (top : r 4 = sp)
    (frame : r 5 = sp + 720#64) (ctx : r 15 = sp + 304#64)
    (size : readLE m (sp + 140#64) 4 = word (sizeField cap n))
    (inline : cap = 0 → n ≤ 28) (small : n < 2 ^ 31)
    (ptr : cap ≠ 0 → readLE m (sp + 112#64) 8 = q) :
    CheckedArrives p ⟨programEntry + 840, r, f, m, fs⟩ (fun t =>
      Calling sp fs r m EvalImages.coreAMD64Sha256WriteBase (programEntry + 876) t ∧
      t.regs 7 = sp + 304#64 ∧ t.regs 6 = (if cap = 0 then sp + 112#64 else q) ∧
      t.regs 2 = word n) := by
  have ex := (linkedPiece linked .digest).2
  replace linked := (linkedPiece linked .digest).1
  simp only [Piece.image] at linked ex
  rw [show programEntry + 840 = Piece.digest.base + 5 by decide]
  by_cases none : cap = 0
  · have short := inline none
    rw [sizeField, ite_eq_left none] at size
    have low := Counts.low (n := n) (by omega)
    have value := Counts.value (n := n) (by omega)
    have direct := Counts.inline (n := n) (by omega)
    x86_steps 2 linked ex room [top, frame, ctx, size, low, value, direct, short, Counts.low28,
      decide_true, ↓reduceIte] 33
    simp only [none, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only; decide, rfl,
      by rw [linkSlot_eq]; rfl, by rw [linkSlot_eq]; rfl, by simp [calleeSaved, put_apply]⟩,
      rfl, rfl, rfl⟩
  · rw [sizeField, ite_eq_right none] at size
    have ptr := ptr none
    have low := Counts.low (n := n + 29) (by omega)
    have value := Counts.value (n := n + 29) (by omega)
    have direct := Counts.inline (n := n + 29) (by omega)
    have back : ((word (n + 29) + 18446744073709551587#64).truncate 32).zeroExtend 64 = word n := by
      rw [← Counts.add, BitVec.add_assoc, show (word 29 + 18446744073709551587#64 : Word) = 0#64 by
        decide, BitVec.add_zero, Counts.low (by omega)]
    x86_steps 3 linked ex room [top, frame, ctx, size, ptr, low, value, direct, Counts.biased,
      Counts.low28, Bool.false_eq_true, ↓reduceIte] 33
    simp only [none, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only; decide, rfl,
      by rw [linkSlot_eq]; rfl, by rw [linkSlot_eq]; rfl, by simp [calleeSaved, put_apply]⟩,
      rfl, rfl, back⟩

/-- The digest goes into the frame. -/
theorem digestFinish (linked : Linked p m) (room : StackRoom p 67808 744 0 sp) (top : r 4 = sp)
    (frame : r 5 = sp + 720#64) (ctx : r 0 = sp + 304#64) :
    CheckedArrives p ⟨programEntry + 876, r, f, m, fs⟩ (fun t =>
      Calling sp fs r m EvalImages.coreAMD64Sha256FinalizeBase (programEntry + 891) t ∧
      t.regs 7 = sp + 304#64 ∧ t.regs 6 = sp + 144#64) := by
  have ex := (linkedPiece linked .digest).2
  replace linked := (linkedPiece linked .digest).1
  simp only [Piece.image] at linked ex
  rw [show programEntry + 876 = Piece.digest.base + 41 by decide]
  x86_steps 1 linked ex room [top, frame, ctx]
  exact ⟨by dsimp only; decide, _, .refl, ⟨by dsimp only; decide, rfl,
    by rw [linkSlot_eq]; rfl, by rw [linkSlot_eq]; rfl, by simp [calleeSaved, put_apply]⟩, rfl,
    rfl⟩

/-- The digest is compared with the program in four words. -/
theorem digestCompare (linked : Linked p m) (room : StackRoom p 67808 744 0 sp)
    (frame : r 5 = sp + 720#64) (cell : readLE m (sp + 56#64) 8 = object)
    (read : UserSpan p.readable object 8) (first : readLE m object 8 = data)
    (can : UserSpan p.readable data 32) :
    CheckedArrives p ⟨programEntry + 891, r, f, m, fs⟩ (fun t =>
      t.pc = (if ShaReply.argument m (sp + 144#64) 32 = ShaReply.argument m data 32
        then programEntry + 954 else programEntry + 1040) ∧
      t.fsBase = fs ∧ (∀ j, j ≠ 0 → j ≠ 1 → j ≠ 2 → t.regs j = r j) ∧ t.mem = m) := by
  have ex := (linkedPiece linked .digest).2
  replace linked := (linkedPiece linked .digest).1
  simp only [Piece.image] at linked ex
  rw [show programEntry + 891 = Piece.digest.base + 56 by decide]
  have c0 : UserSpan p.readable data 8 := can.head 8 (by decide)
  have c8 := can.at_ 8 8 (by decide)
  have c16 := can.at_ 16 8 (by decide)
  have c24 := can.at_ 24 8 (by decide)
  have half (a b c d : Word) : (!(a ^^^ b ||| c ^^^ d) == 0#64) = !decide (c = d ∧ a = b) := by
    by_cases one : a = b <;> by_cases two : c = d <;> simp [one, two]
  have same : ShaReply.argument m (sp + 144#64) 32 = ShaReply.argument m data 32 ↔
      (readLE m (sp + 144#64) 8 = readLE m data 8 ∧
        readLE m (sp + 152#64) 8 = readLE m (data + 8#64) 8) ∧
      readLE m (sp + 160#64) 8 = readLE m (data + 16#64) 8 ∧
        readLE m (sp + 168#64) 8 = readLE m (data + 24#64) 8 := by
    refine argument_quad.trans ⟨fun h => ?_, fun h i lt => ?_⟩
    · have h0 := h 0 (by decide)
      have h1 := h 1 (by decide)
      have h2 := h 2 (by decide)
      have h3 := h 3 (by decide)
      simp only [word, Nat.reduceMul, BitVec.add_zero, BitVec.add_assoc, BitVec.reduceAdd]
        at h0 h1 h2 h3
      exact ⟨⟨h0, h1⟩, h2, h3⟩
    · obtain ⟨⟨h0, h1⟩, h2, h3⟩ := h
      interval_cases i <;>
        simpa only [word, Nat.reduceMul, BitVec.add_zero, BitVec.add_assoc, BitVec.reduceAdd]
  simp only [same]
  x86_block linked
  x86_norm [frame, cell, first, half]
  refine ⟨by stack_access room, by stack_access room, read, by stack_access room, c0, c8, ?_⟩
  by_cases front : readLE m (sp + 144#64) 8 = readLE m data 8 ∧
      readLE m (sp + 152#64) 8 = readLE m (data + 8#64) 8
  · simp only [front, and_self, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      true_and]
    x86_block linked
    x86_norm [frame, half]
    refine ⟨by stack_access room, by stack_access room, c24, c16, ?_⟩
    by_cases back : readLE m (sp + 160#64) 8 = readLE m (data + 16#64) 8 ∧
        readLE m (sp + 168#64) 8 = readLE m (data + 24#64) 8
    · simp only [back, and_self, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl,
        fun j zero one two => by simp [put_apply, zero, one, two], rfl⟩
    · simp only [back, decide_false, Bool.not_false, ↓reduceIte]
      exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl,
        fun j zero one two => by simp [put_apply, zero, one, two], rfl⟩
  · simp only [front, decide_false, Bool.not_false, ↓reduceIte, false_and]
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl,
      fun j zero one two => by simp [put_apply, zero, one, two], rfl⟩

/-- ExecuteWitnessScript is called without the last witness item. -/
theorem digestCall (linked : Linked p m) (room : StackRoom p 67808 744 0 sp) (top : r 4 = sp)
    (frame : r 5 = sp + 720#64) (count : r 12 = word (n + 1))
    (user : readLE m (sp + 40#64) 8 = checker) (word_ : readLE m (sp + 52#64) 4 = flags) :
    CheckedArrives p ⟨programEntry + 954, r, f, m, fs⟩ (fun t =>
      t.pc = executeEntry ∧ t.fsBase = fs ∧ t.regs 4 = sp + 18446744073709551592#64 ∧
      (∀ j ∈ calleeSaved, t.regs j = r j) ∧ t.regs 7 = r 14 ∧ t.regs 6 = word n ∧
      t.regs 2 = sp + 112#64 ∧ t.regs 1 = (flags.truncate 32).zeroExtend 64 ∧ t.regs 8 = 1 ∧
      t.regs 9 = checker ∧ Changes (spots sp [(18446744073709551592#64, 24)]) m t.mem ∧
      Cells t.mem sp [(18446744073709551592#64, 8, programEntry + 1003),
        (18446744073709551600#64, 8, sp + 528#64), (18446744073709551608#64, 8, r 13)]) := by
  have ex := (linkedPiece linked .digest).2
  replace linked := (linkedPiece linked .digest).1
  simp only [Piece.image] at linked ex
  rw [show programEntry + 954 = Piece.digest.base + 119 by decide]
  have less : word (n + 1) + 18446744073709551615#64 = word n := by
    rw [← Counts.add, BitVec.add_assoc, show (word 1 + 18446744073709551615#64 : Word) = 0#64 by
      decide, BitVec.add_zero]
  x86_steps 3 linked ex room [top, frame, count, user, word_, less]
  refine ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, rfl, ?_, rfl, rfl, rfl, rfl,
    rfl, rfl, by spot_changes, ?_⟩
  · simp [calleeSaved, put_apply]
  · simp only [Cells, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
      and_true]
    stack_reads
    exact ⟨by decide, trivial, trivial⟩

/-- The script has another hash. -/
theorem digestMismatch (linked : Linked p m) (room : StackRoom p 67808 744 0 sp)
    (frame : r 5 = sp + 720#64) (status : r 13 = err) (some : err ≠ 0)
    (write : UserSpan p.writable err 4) (size : readLE m (sp + 140#64) 4 = word n)
    (small : n < 2 ^ 32) :
    CheckedArrives p ⟨programEntry + 1040, r, f, m, fs⟩ (fun t => t.pc = programEntry + 300 ∧
      t.fsBase = fs ∧ t.regs 4 = r 4 ∧ t.regs 5 = sp + 720#64 ∧ t.regs 0 = word n ∧
      t.mem = storeLE 4 (storeLE 1 m (sp + 56#64) 0) err 39) := by
  have ex := (linkedPiece linked .mismatch).2
  replace linked := (linkedPiece linked .mismatch).1
  simp only [Piece.image] at linked ex
  rw [show programEntry + 1040 = Piece.mismatch.base + 0 by decide]
  have none : (err == 0#64) = false := beq_false_of_ne some
  x86_steps 4 linked ex room [frame, status, size, none, Counts.low small, Bool.false_eq_true,
    ↓reduceIte]
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, rfl, frame, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Witness
