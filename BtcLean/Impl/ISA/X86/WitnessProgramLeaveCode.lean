import BtcLean.Impl.ISA.HeapPoke
import BtcLean.Impl.ISA.HeapScriptSnoc
import BtcLean.Impl.ISA.X86.WitnessProgramEnter

/-!
  # The exits of x86-64 VerifyWitnessProgram

  Every way out ends with the same block. The result waits in one byte of
  the frame, and a script that does not fit in its object goes back to the
  storage first.

  Checked claims:
  * A malformed program or witness sets its status, and the result is false.
  * The result of ExecuteWitnessScript is passed on.
  * The caller's registers and its stack are restored.
-/

namespace BtcLean.Impl.ISA.X86.Witness

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig hiding Linked
open Program
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {fs sp guard err back data code : Word}
  {r g : Nat → Word} {f : Flags} {n cap : Nat} {bytes : List UInt8}

/-- The function has set the status `code` and goes to its epilogue. -/
structure ProgramBad (r : Nat → Word) (m : Memory) (fs sp err code : Word) (t : State) : Prop where
  /-- The program counter. -/
  pc : t.pc = programEntry + 317
  /-- The thread base. -/
  tls : t.fsBase = fs
  /-- The registers. -/
  regs : ∀ j, j ≠ 0 → t.regs j = r j
  /-- The status and the result. -/
  mem : t.mem = storeLE 1 (storeLE 4 m err code) (sp + 56#64) 0

/-- The result false is stored. -/
private theorem badTail (linked : Linked p m) (room : StackRoom p 67808 744 0 sp)
    (frame : r 5 = sp + 720#64) :
    CheckedArrives p ⟨programEntry + 390, r, f, m, fs⟩ (fun t => t.pc = programEntry + 317 ∧
      t.fsBase = fs ∧ t.regs = r ∧ t.mem = storeLE 1 m (sp + 56#64) 0) := by
  have ex := (linkedPiece linked .script).2
  replace linked := (linkedPiece linked .script).1
  simp only [Piece.image] at linked ex
  rw [show programEntry + 390 = Piece.script.base + 22 by decide]
  x86_steps 2 linked ex room [frame]
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, rfl, rfl⟩

/-- A store to the status word keeps the code. -/
private theorem Linked.status (linked : Linked p m) (write : UserSpan p.writable err 4) :
    Linked p (storeLE 4 m err code) :=
  linked.changes (rs := [(err, 4)]) storeLE_changes fun _ mem =>
    List.mem_singleton.mp mem ▸ write

/-- The status is stored as well. -/
private theorem badStatus (linked : Linked p m) (room : StackRoom p 67808 744 0 sp)
    (frame : r 5 = sp + 720#64) (status : r 13 = err) (write : UserSpan p.writable err 4)
    (value : r 0 = code) :
    CheckedArrives p ⟨programEntry + 228, r, f, m, fs⟩ (ProgramBad r m fs sp err code) := by
  have whole := linked
  have ex := (linkedPiece linked .start).2
  replace linked := (linkedPiece linked .start).1
  simp only [Piece.image] at linked ex
  rw [show programEntry + 228 = Piece.start.base + 228 by decide]
  x86_steps 2 linked ex room [status, value]
  obtain ⟨user, t, path, pc, tls, regs, mem⟩ := badTail (f := f) (fs := fs)
    (whole.status (code := code) write) room frame
  rw [show Piece.start.base + 390#64 = programEntry + 390 by decide]
  exact ⟨user, t, path, pc, tls, fun j _ => congrFun regs j, mem⟩

/-- A register that no later step reads may differ. -/
private theorem ProgramBad.after {q : Nat → Word} {t : State} (h : ProgramBad q m fs sp err code t)
    (same : ∀ j, j ≠ 0 → q j = r j) : ProgramBad r m fs sp err code t :=
  ⟨h.pc, h.tls, fun j some => (h.regs j some).trans (same j some), h.mem⟩

/-- The size of the program is neither 20 nor 32. -/
theorem badSize (linked : Linked p m) (room : StackRoom p 67808 744 0 sp)
    (frame : r 5 = sp + 720#64) (arg : r 9 = err) (status : r 13 = err) (some : err ≠ 0)
    (write : UserSpan p.writable err 4) :
    CheckedArrives p ⟨programEntry + 214, r, f, m, fs⟩ (ProgramBad r m fs sp err 37) := by
  have whole := linked
  have ex := (linkedPiece linked .start).2
  replace linked := (linkedPiece linked .start).1
  simp only [Piece.image] at linked ex
  rw [show programEntry + 214 = Piece.start.base + 214 by decide]
  have none : (err == 0#64) = false := beq_false_of_ne some
  x86_steps 2 linked ex room [arg, none, Bool.false_eq_true, ↓reduceIte] 228
  rw [show Piece.start.base + 228#64 = programEntry + 228 by decide]
  obtain ⟨user, t, path, h⟩ := badStatus (r := put r 0 37#64) (f := Flags.logic true err)
    (fs := fs) (code := 37) whole room frame status write rfl
  exact ⟨user, t, path, h.after fun j some => by simp [put_apply, some]⟩

/-- The witness of a script hash is empty. -/
theorem badEmpty (linked : Linked p m) (room : StackRoom p 67808 744 0 sp)
    (frame : r 5 = sp + 720#64) (status : r 13 = err) (some : err ≠ 0) (count : r 12 = 0)
    (write : UserSpan p.writable err 4) :
    CheckedArrives p ⟨programEntry + 368, r, f, m, fs⟩ (ProgramBad r m fs sp err 38) := by
  have whole := linked
  have ex := (linkedPiece linked .script).2
  replace linked := (linkedPiece linked .script).1
  simp only [Piece.image] at linked ex
  rw [show programEntry + 368 = Piece.script.base + 0 by decide]
  have none : (err == 0#64) = false := beq_false_of_ne some
  x86_steps 3 linked ex room [count, status, none, beq_self_eq_true, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte] 390
  rw [show Piece.script.base + 22#64 = programEntry + 390 by decide]
  obtain ⟨user, t, path, pc, tls, regs, mem⟩ := badTail (f := Flags.logic true err) (fs := fs)
    (whole.status (code := 38) write) room frame
  exact ⟨user, t, path, pc, tls, fun j _ => congrFun regs j, mem⟩

/-- The witness of a key hash has two items. -/
theorem countTwo (linked : Linked p m) (room : StackRoom p 67808 744 0 sp)
    (frame : r 5 = sp + 720#64) (arg : r 9 = err) (status : r 13 = err) (some : err ≠ 0)
    (count : r 12 = word n) (few : n < 2 ^ 32) (write : UserSpan p.writable err 4) :
    CheckedArrives p ⟨programEntry + 544, r, f, m, fs⟩ (fun t =>
      if n = 2 then t.pc = programEntry + 1080 ∧ t.fsBase = fs ∧ t.regs = r ∧ t.mem = m
      else ProgramBad r m fs sp err 39 t) := by
  have whole := linked
  have ex := (linkedPiece linked .count).2
  replace linked := (linkedPiece linked .count).1
  simp only [Piece.image] at linked ex
  rw [show programEntry + 544 = Piece.count.base + 0 by decide]
  have none : (err == 0#64) = false := beq_false_of_ne some
  have two : (word n == 2#64) = decide (n = 2) := Counts.same (by omega) (by decide)
  by_cases h : n = 2
  · x86_steps 1 linked ex room [count, two, h, decide_true, ↓reduceIte]
    exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, rfl, rfl⟩
  · x86_steps 2 linked ex room [count, two, h, decide_false, arg, none, Bool.not_false,
      Bool.false_eq_true, ↓reduceIte]
    rw [show Piece.count.base + 18446744073709551300#64 = programEntry + 228 by decide]
    obtain ⟨user, t, path, h⟩ := badStatus (r := put r 0 39#64) (f := Flags.logic true err)
      (fs := fs) (code := 39) whole room frame status write rfl
    exact ⟨user, t, path, h.after fun j some => by simp [put_apply, some]⟩

/-- The result of ExecuteWitnessScript is kept while its arguments are
removed. -/
theorem programResume (linked : Linked p m) (room : StackRoom p 67808 744 0 sp)
    (top : r 4 = sp + 18446744073709551600#64) (frame : r 5 = sp + 720#64)
    (size : readLE m (sp + 140#64) 4 = word n) (small : n < 2 ^ 32) :
    CheckedArrives p ⟨programEntry + 1003, r, f, m, fs⟩ (fun t => t.pc = programEntry + 300 ∧
      t.fsBase = fs ∧ t.regs 4 = sp ∧ t.regs 5 = sp + 720#64 ∧
      t.regs 0 = word n ∧ t.mem = storeLE 1 m (sp + 56#64) (r 0)) := by
  have ex := (linkedPiece linked .digest).2
  replace linked := (linkedPiece linked .digest).1
  simp only [Piece.image] at linked ex
  rw [show programEntry + 1003 = Piece.digest.base + 168 by decide]
  x86_steps 2 linked ex room [top, frame, size, Counts.low small]
  exact ⟨by dsimp only; decide, _, .refl, by dsimp only; decide, rfl, rfl, frame, rfl, rfl⟩

/-- An external script goes back to the storage. -/
theorem programFree (linked : Linked p m) (room : StackRoom p 67808 744 0 sp)
    (top : r 4 = sp) (frame : r 5 = sp + 720#64) (size : r 0 = word (sizeField cap n))
    (inline : cap = 0 → n ≤ 28) (small : n < 2 ^ 31)
    (ptr : cap ≠ 0 → readLE m (sp + 112#64) 8 = data) :
    CheckedArrives p ⟨programEntry + 300, r, f, m, fs⟩ (fun t =>
      if cap = 0 then t.pc = programEntry + 317 ∧ t.fsBase = fs ∧ t.regs = r ∧ t.mem = m
      else Calling sp fs r m (HeapService.free).base (programEntry + 317) t ∧
        t.regs 7 = data) := by
  have ex := (linkedPiece linked .leave).2
  replace linked := (linkedPiece linked .leave).1
  simp only [Piece.image] at linked ex
  rw [show programEntry + 300 = Piece.leave.base + 0 by decide]
  by_cases none : cap = 0
  · have short := inline none
    rw [sizeField, ite_eq_left none] at size
    have low := Counts.low (n := n) (by omega)
    have value := Counts.value (n := n) (by omega)
    have direct := Counts.inline (n := n) (by omega)
    x86_steps 1 linked ex room [size, low, value, direct, short, Counts.low28, decide_true,
      ↓reduceIte] 17
    refine ⟨by dsimp only; decide, _, .refl, ?_⟩
    dsimp only
    rw [ite_eq_left none]
    exact ⟨by decide, rfl, rfl, rfl⟩
  · rw [sizeField, ite_eq_right none] at size
    have ptr := ptr none
    have low := Counts.low (n := n + 29) (by omega)
    have value := Counts.value (n := n + 29) (by omega)
    have direct := Counts.inline (n := n + 29) (by omega)
    x86_walk linked ex room [top, frame, size, ptr, low, value, direct, Counts.biased, Counts.low28,
      Bool.false_eq_true, ↓reduceIte] 17
    refine ⟨by dsimp only; decide, _, .refl, ?_⟩
    dsimp only
    rw [ite_eq_right none]
    refine ⟨⟨by dsimp only [HeapService.base]; decide, rfl, by rw [linkSlot_eq]; rfl, ?_, ?_⟩, ?_⟩
    · rw [linkSlot_eq]; rfl
    · simp [calleeSaved, put_apply]
    · simp [put_apply]

/-- The epilogue. -/
theorem programLeave (linked : Linked p m) (room : StackRoom p 67808 744 0 sp)
    (frame : r 5 = sp + 720#64) (tls : UserSpan p.readable (fs + 40#64) 8)
    (canary : readLE m (fs + 40#64) 8 = guard) (cells : Cells m sp [(664#64, 8, guard),
      (680#64, 8, g 3), (688#64, 8, g 12), (696#64, 8, g 13), (704#64, 8, g 14),
      (712#64, 8, g 15), (720#64, 8, g 5), (728#64, 8, back)]) (user : back.toNat < 2 ^ 47) :
    CheckedArrives p ⟨programEntry + 317, r, f, m, fs⟩ (fun t =>
      t.pc = back ∧ t.regs 4 = sp + 736#64 ∧ (∀ j ∈ calleeSaved, t.regs j = g j) ∧
      t.fsBase = fs ∧ t.mem = m ∧ t.regs 0 = readLE m (sp + 56#64) 1) := by
  have ex := (linkedPiece linked .leave).2
  replace linked := (linkedPiece linked .leave).1
  simp only [Piece.image] at linked ex
  simp only [Cells, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
    and_true] at cells
  obtain ⟨saved, s3, s12, s13, s14, s15, s5, link⟩ := cells
  rw [show programEntry + 317 = Piece.leave.base + 17 by decide]
  x86_steps 1 linked ex room [frame, saved, canary, BitVec.sub_self, beq_self_eq_true,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  x86_block linked
  simp only [frame, BitVec.ofNat_eq_ofNat, BitVec.reduceNeg, BitVec.reduceAdd, BitVec.zero_add,
    BitVec.add_assoc, s3, s12, s13, s14, s15, s5, link, calleeSaved_all]
  refine ⟨room.load _ 1 (by decide), room.load _ 8 (by decide), room.load _ 8 (by decide),
    room.load _ 8 (by decide), room.load _ 8 (by decide), room.load _ 8 (by decide),
    room.load _ 8 (by decide), room.load _ 8 (by decide), user, trivial, trivial, ?_⟩
  simp

end BtcLean.Impl.ISA.X86.Witness
