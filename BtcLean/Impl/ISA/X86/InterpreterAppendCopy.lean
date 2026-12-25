import BtcLean.Impl.ISA.X86.InterpreterAppendEnter
import BtcLean.Impl.ISA.X86.InterpreterCopySplit

/-!
  # Copying the contents in the push function on x86-64

  The header gets the new block. One byte is copied directly, and memmove
  copies more bytes.

  Checked claims:
  * The start and the end of the block are in the header before the copy.
  * Both ways lead to +415 with the block and the length in registers.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {sp fs vec out item array place ptr a : Word} {n len : Nat}

/-- The header receives the block, and the copy starts. -/
theorem appendPlace (helpers : StackHelpers p m) (room : StackRoom p 4104 112 0 sp)
    (top : r 4 = sp) (kept : ∀ j ∈ calleeSaved, r j = append out vec item place array n j)
    (block : r 0 = a) (size : readLE m (sp + 8#64) 8 = word len)
    (write : UserSpan p.writable place 24) (access : UserSpan p.readable item 16)
    (first : readLE m item 8 = ptr) (last : readLE m (item + 8#64) 8 = ptr + word len)
    (pos : 0 < len) (small : len ≤ 520) (from_ : UserSpan p.readable ptr 1)
    (into : UserSpan p.writable a 1) :
    CheckedArrives p ⟨coreAMD64StackPushBase + 350, r, f, m, fs⟩ (fun t => ∃ heap,
      Changes ((place, 24) :: spots sp [(18446744073709551608#64, 8)]) m heap ∧
      readLE heap place 8 = a ∧ readLE heap (place + 16#64) 8 = a + word len ∧
      if len = 1 then t.pc = coreAMD64StackPushBase + 415 ∧ t.regs 4 = sp ∧ t.fsBase = fs ∧
        (∀ j ∈ calleeSaved, t.regs j = append out vec (word len) place array n j) ∧
        t.regs 1 = a ∧ t.mem = storeLE 1 heap a (readLE heap ptr 1)
      else Calling sp fs (append out vec (word len) place array n) heap (HeapService.move).base
          (coreAMD64StackPushBase + 412) t ∧
        t.regs 7 = a ∧ t.regs 6 = ptr ∧ t.regs 2 = word len) := by
  have linked := (helpers .push).1
  have ex := (helpers .push).2
  simp only [Helper.base, Helper.image] at linked ex
  have i8 : UserSpan p.readable (item + 8#64) 8 := access.field 8 8 (by decide)
  have i0 : UserSpan p.readable item 8 := by simpa using access.field 0 8 (by decide)
  have w16 : UserSpan p.writable (place + 16#64) 8 := write.field 16 8 (by decide)
  have w0 : UserSpan p.writable place 16 := by simpa using write.field 0 16 (by decide)
  rw [calleeSaved_all] at kept
  obtain ⟨r3, r5, r12, r13, r14, r15⟩ := kept
  simp only [append] at r3 r5 r12 r13 r14 r15
  have sum : word len + a = a + word len := BitVec.add_comm _ _
  x86_steps 3 linked ex room [top, block, r12, r13, size, first, last, Counts.span,
    Counts.distance, sum]
  have value := Counts.value (n := len) (by omega)
  have cond : decide ((word len).toInt ≤ (1#64 : Word).toInt) = decide (len = 1) := by
    rw [BitVec.toInt_eq_toNat_of_lt (by omega), value]
    have : (1#64 : Word).toInt = 1 := by decide
    exact decide_eq_decide.mpr (by omega)
  have built : Changes ((place, 24) :: spots sp [(18446744073709551608#64, 8)]) m
      (storeLE 8 (storeLE 8 (storeLE 8 m place a) (place + 8#64) a) (place + 16#64)
        (a + word len)) := by
    have edge : (place, 24) ∈ (place, 24) :: spots sp [((18446744073709551608#64 : Word), 8)] :=
      List.mem_cons_self
    move_changes
  have one : readLE (storeLE 8 (storeLE 8 (storeLE 8 m place a) (place + 8#64) a) (place + 16#64)
      (a + word len)) place 8 = a := by
    rw [StackReads.topSkips _ (by decide), StackReads.topSkips _ (by decide), StackReads.eight]
  rw [cond]
  by_cases single : len = 1
  · subst single
    simp only [decide_true, ↓reduceIte]
    x86_steps 3 linked ex room [top, word, beq_self_eq_true, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte] 415
    exact ⟨by dsimp only; decide, _, .refl, _, built, one, StackReads.eight _ _ _, rfl,
      by simp [put_apply, top], rfl, by simp [calleeSaved, put_apply, append,
        r3, r5, r13, r14, r15],
      by simp [put_apply], rfl⟩
  · simp only [single, decide_false, Bool.false_eq_true, ↓reduceIte]
    x86_walk linked ex room [top]
    refine ⟨by dsimp only; decide, _, .refl, _, built, one, StackReads.eight _ _ _,
      ⟨?_, rfl, by rw [linkSlot_eq], ?_, ?_⟩, rfl, rfl, rfl⟩
    · dsimp only [HeapService.base]; decide
    · rw [linkSlot_eq]; rfl
    · simp [calleeSaved, put_apply, append, r3, r5, r13, r14, r15]

/-- memmove returns the start of the copy. -/
theorem appendCopied (helpers : StackHelpers p m) (top : r 4 = sp)
    (kept : ∀ j ∈ calleeSaved, r j = append out vec (word len) place array n j)
    (block : r 0 = a) :
    CheckedArrives p ⟨coreAMD64StackPushBase + 412, r, f, m, fs⟩ (fun t =>
      t.pc = coreAMD64StackPushBase + 415 ∧ t.regs 4 = sp ∧ t.fsBase = fs ∧
        (∀ j ∈ calleeSaved, t.regs j = append out vec (word len) place array n j) ∧
        t.regs 1 = a ∧ t.mem = m) := by
  have linked := (helpers .push).1
  have ex := (helpers .push).2
  simp only [Helper.base, Helper.image] at linked ex
  x86_steps 1 linked ex ex [top, block] 415
  exact ⟨by dsimp only; decide, _, .refl, rfl, by simp [put_apply, top], rfl,
    fun j mem => by rw [← kept j mem]; revert j; simp [calleeSaved, put_apply],
    by simp [put_apply], rfl⟩

end BtcLean.Impl.ISA.X86.Interpreter
