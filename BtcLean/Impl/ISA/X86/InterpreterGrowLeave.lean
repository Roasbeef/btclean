import BtcLean.Impl.ISA.X86.InterpreterGrowMove

/-!
  # Installing the larger block of a stack on x86-64

  The three pointers of the stack are stored last. The function then
  checks the guard and restores the caller's registers.

  Checked claims:
  * The stack header describes the new block and one more element.
  * The function returns to its caller with the saved registers.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {r g : Nat → Word} {f : Flags}
  {sp fs vec out array last guard back : Word} {n cap : Nat}

/-- The three pointers of the stack are stored. -/
theorem growInstall (linked : Linked p m) (room : StackRoom p 4104 112 0 sp) (top : r 4 = sp)
    (kept : ∀ j ∈ calleeSaved, r j = growing out vec last array n j)
    (size : readLE m (sp + 16#64) 8 = word cap) (write : UserSpan p.writable vec 24) :
    CheckedArrives p ⟨growEntry + 433, r, f, m, fs⟩ (fun t =>
      t.pc = growEntry + 458 ∧ t.regs 4 = sp ∧ t.fsBase = fs ∧ Changes [(vec, 24)] m t.mem ∧
      readLE t.mem vec 8 = array ∧ readLE t.mem (vec + 8#64) 8 = last ∧
      readLE t.mem (vec + 16#64) 8 = array + word (24 * cap)) := by
  have ex := (linked .copy).2
  replace linked := (linked .copy).1
  simp only [Code.base, Code.image] at linked ex
  have w0 : UserSpan p.writable vec 8 := by simpa using write.field 0 8 (by decide)
  have w8 : UserSpan p.writable (vec + 8#64) 8 := write.field 8 8 (by decide)
  have w16 : UserSpan p.writable (vec + 16#64) 8 := write.field 16 8 (by decide)
  rw [calleeSaved_all] at kept
  obtain ⟨r3, r5, r12, r13, r14, r15⟩ := kept
  simp only [growing] at r3 r5 r12 r13 r14 r15
  x86_steps 3 linked ex room [top, size, r13, r14, r15] 458
  have times : (word cap + word cap <<< 1) <<< 3 = word (24 * cap) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, word, BitVec.toNat_ofNat,
      Nat.shiftLeft_eq]
    omega
  rw [times]
  refine ⟨by dsimp only; decide, _, .refl, rfl, by simp [put_apply, top], rfl, ?_, ?_, ?_, ?_⟩
  · exact StackReads.field (StackReads.field (StackReads.fieldTop .refl (by decide)) _ (by decide))
      _ (by decide)
  all_goals stack_reads

/-- The epilogue checks the guard and restores the caller's registers. -/
theorem growLeave (linked : Linked p m) (room : StackRoom p 4104 112 0 sp) (top : r 4 = sp)
    (tls : UserSpan p.readable (fs + 40#64) 8)
    (canary : readLE m (fs + 40#64) 8 = guard) (saved : Slots m sp (growSaved g guard back))
    (user : back.toNat < 2 ^ 47) :
    CheckedArrives p ⟨growEntry + 458, r, f, m, fs⟩ (fun t => t.pc = back ∧
      t.regs 4 = sp + 112#64 ∧ (∀ j ∈ calleeSaved, t.regs j = g j) ∧ t.fsBase = fs ∧
      t.mem = m) := by
  have ex := (linked .copy).2
  replace linked := (linked .copy).1
  simp only [Code.base, Code.image] at linked ex
  simp only [Slots, growSaved, List.forall_mem_cons, BitVec.ofNat_eq_ofNat] at saved
  obtain ⟨s40, s56, s64, s72, s80, s88, s96, s104, -⟩ := saved
  x86_steps 1 linked ex room [top, s40, canary, BitVec.sub_self, beq_self_eq_true, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte]
  x86_block linked
  simp only [top, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd, s56, s64, s72, s80, s88, s96,
    s104, calleeSaved_all]
  refine ⟨by stack_access room, by stack_access room, by stack_access room, by stack_access room,
    by stack_access room, by stack_access room, by stack_access room, user, trivial, trivial, ?_⟩
  simp

end BtcLean.Impl.ISA.X86.Interpreter
