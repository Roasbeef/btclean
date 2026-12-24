import BtcLean.Impl.ISA.X86.InterpreterGrowItem

/-!
  # Copying the contents of a new stack element on x86-64

  The header of the new element receives the new block. One byte is copied
  by the function itself, and longer contents by memmove.

  Checked claims:
  * The start and the end of the block are in the header before the copy.
  * Both ways lead to +280 with the block and the length in registers.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {sp fs vec out item array place ptr a : Word} {n len : Nat}

/-- The ranges written before the copy. -/
def copyRanges (sp place : Word) : List (Word × Nat) :=
  (place, 24) :: spots sp [(18446744073709551608#64, 8), (8#64, 8)]

/-- The header of the element is on neither side of the frame. -/
theorem place_far {o : Word} {k : Nat}
    (away : DisjointRead (sp - BitVec.ofNat 64 4104) 4216 place 24)
    (fit : (o + 4104#64).toNat + 8 ≤ 4216) (inside : k + 8 ≤ 24) :
    DisjointRead (sp + o) 8 (place + BitVec.ofNat 64 k) 8 := by
  have := (away.storeField (o + 4104#64).toNat 8 fit).field k 8 inside
  rwa [show sp - BitVec.ofNat 64 4104 + BitVec.ofNat 64 (o + 4104#64).toNat = sp + o by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm o, ← BitVec.add_assoc,
      BitVec.sub_add_cancel]] at this

/-- The header receives the block, and the copy starts. -/
theorem growPlace (linked : Linked p m) (room : StackRoom p 4104 112 0 sp) (top : r 4 = sp)
    (kept : ∀ j ∈ calleeSaved, r j = growing out vec place array n j) (block : r 0 = a)
    (src : readLE m (sp + 8#64) 8 = item) (size : readLE m (sp + 24#64) 8 = word len)
    (write : UserSpan p.writable place 24)
    (away : DisjointRead (sp - BitVec.ofNat 64 4104) 4216 place 24)
    (access : UserSpan p.readable item 16)
    (first : readLE m item 8 = ptr) (last : readLE m (item + 8#64) 8 = ptr + word len)
    (pos : 0 < len) (small : len ≤ 520) (from_ : UserSpan p.readable ptr 1)
    (into : UserSpan p.writable a 1) :
    CheckedArrives p ⟨growEntry + 206, r, f, m, fs⟩ (fun t => ∃ heap,
      Changes (copyRanges sp place) m heap ∧ readLE heap place 8 = a ∧
      readLE heap (place + 16#64) 8 = a + word len ∧
      if len = 1 then t.pc = growEntry + 280 ∧ t.regs 4 = sp ∧ t.fsBase = fs ∧
        (∀ j ∈ calleeSaved, t.regs j = growing out vec place array n j) ∧
        t.regs 1 = a ∧ t.regs 2 = word len ∧ t.mem = storeLE 1 heap a (readLE heap ptr 1)
      else Calling sp fs (growing out vec place array n) heap (HeapService.move).base
          (growEntry + 272) t ∧
        t.regs 7 = a ∧ t.regs 6 = ptr ∧ t.regs 2 = word len ∧
        readLE heap (sp + 8#64) 8 = word len) := by
  have ex := (linked .copy).2
  replace linked := (linked .copy).1
  simp only [Code.base, Code.image] at linked ex
  have i8 : UserSpan p.readable (item + 8#64) 8 := access.field 8 8 (by decide)
  have i0 : UserSpan p.readable item 8 := by simpa using access.field 0 8 (by decide)
  have w16 : UserSpan p.writable (place + 16#64) 8 := write.field 16 8 (by decide)
  have w0 : UserSpan p.writable place 16 := by simpa using write.field 0 16 (by decide)
  rw [calleeSaved_all] at kept
  obtain ⟨r3, r5, r12, r13, r14, r15⟩ := kept
  simp only [growing] at r3 r5 r12 r13 r14 r15
  x86_steps 3 linked ex room [top, block, r14, src, size, first, last, Counts.span,
    Counts.distance] 568
  have value := Counts.value (n := len) (by omega)
  have cond : decide ((word len).toInt ≤ (1#64 : Word).toInt) = decide (len = 1) := by
    rw [BitVec.toInt_eq_toNat_of_lt (by omega), value]
    have : (1#64 : Word).toInt = 1 := by decide
    exact decide_eq_decide.mpr (by omega)
  have built : Changes (copyRanges sp place) m
      (storeLE 8 (storeLE 8 (storeLE 8 m place a) (place + 8#64) a) (place + 16#64)
        (word len + a)) :=
    have own : (place, 24) ∈ copyRanges sp place := List.mem_cons_self
    ((Changes.store own (off := 0) (by decide) (by simp) _ _).trans
      (.store own (off := 8) (by decide) rfl _ _)).trans
      (.store own (off := 16) (by decide) rfl _ _)
  have low (o : Word) (fit : ∀ i : Fin 8, 8 ≤ (0#64 + BitVec.ofNat 64 i.val - o).toNat) :
      DisjointRead (place + o) 8 place 8 := by
    simpa using DisjointRead.atOffsets (dst := o) (src := 0#64) (width := 8) (count := 8) place fit
  have one : readLE (storeLE 8 (storeLE 8 (storeLE 8 m place a) (place + 8#64) a) (place + 16#64)
      (word len + a)) place 8 = a := by
    rw [(low 16#64 (by decide)).read_store, (low 8#64 (by decide)).read_store, StackReads.eight]
  rw [cond]
  by_cases single : len = 1
  · subst single
    simp only [decide_true, ↓reduceIte]
    x86_steps 3 linked ex room [top, word, beq_self_eq_true, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte] 280
    refine ⟨by dsimp only; decide, _, .refl, _, built, one,
      (StackReads.eight _ _ _).trans (BitVec.add_comm _ _), rfl, by simp [put_apply, top], rfl, ?_,
      by simp [put_apply], by simp [put_apply], rfl⟩
    simp [calleeSaved, put_apply, growing, r3, r5, r12, r13, r14, r15]
  · simp only [single, decide_false, Bool.false_eq_true, ↓reduceIte]
    x86_walk linked ex room [top]
    have f0 : DisjointRead (sp + 8#64) 8 place 8 := by
      simpa using place_far (k := 0) away (o := 8#64) (by decide) (by decide)
    refine ⟨by dsimp only; decide, _, .refl, _, ?_, (f0.read_store _ _).trans one, ?_,
      ⟨?_, rfl, by rw [linkSlot_eq], ?_, ?_⟩, rfl, rfl, rfl, StackReads.eight _ _ _⟩
    · exact (built).trans (.store (off := 0) (List.mem_cons_of_mem _ (List.mem_map.mpr
        ⟨(8#64, 8), by simp, rfl⟩)) le_rfl (by simp) _ _)
    · exact ((place_far (k := 16) away (o := 8#64) (by decide) (by decide)).read_store _ _).trans
        ((StackReads.eight _ _ _).trans (BitVec.add_comm _ _))
    · dsimp only [HeapService.base]; decide
    · rw [linkSlot_eq]; rfl
    · simp [calleeSaved, put_apply, growing, r3, r5, r12, r13, r14, r15]

/-- memmove returns the start of the copy. -/
theorem growCopied (linked : Linked p m) (room : StackRoom p 4104 112 0 sp) (top : r 4 = sp)
    (kept : ∀ j ∈ calleeSaved, r j = growing out vec place array n j) (block : r 0 = a)
    (size : readLE m (sp + 8#64) 8 = word len) :
    CheckedArrives p ⟨growEntry + 272, r, f, m, fs⟩ (fun t =>
      t.pc = growEntry + 280 ∧ t.regs 4 = sp ∧ t.fsBase = fs ∧
        (∀ j ∈ calleeSaved, t.regs j = growing out vec place array n j) ∧
        t.regs 1 = a ∧ t.regs 2 = word len ∧ t.mem = m) := by
  have ex := (linked .copy).2
  replace linked := (linked .copy).1
  simp only [Code.base, Code.image] at linked ex
  x86_steps 1 linked ex room [top, block, size] 280
  exact ⟨by dsimp only; decide, _, .refl, rfl, by simp [put_apply, top], rfl,
    fun j mem => by rw [← kept j mem]; revert j; simp [calleeSaved, put_apply],
    by simp [put_apply], by simp [put_apply], rfl⟩

end BtcLean.Impl.ISA.X86.Interpreter
