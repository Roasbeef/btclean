import BtcLean.Impl.ISA.StackImages
import BtcLean.Impl.ISA.X86.StackTactic

/-!
  # The blocks of OP_EQUALVERIFY on x86-64

  The function calls opcodeEqual and then abstractVerify.
-/

namespace BtcLean.Impl.ISA.X86.EqualVerify

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

/-- The linked address of the function. -/
abbrev here : Word := btcdAMD64OpcodeEqualVerifyBase

/-- The frame of the function. -/
abbrev layout : Layout := ⟨48, 40⟩

/-- The words that the function keeps: the opcode record, the engine and the
return address. -/
abbrev saved (op vm link : Word) : Segwit.Fields := [(88, 8, vm), (56, 8, op), (48, 8, link)]

variable {p : Permissions} {H : GoHeap} {sp g op vm link : Word} {depth cost : Nat}
  {I : Word → Prop} {start first : Memory} {rs : List (Word × Nat)} {s : State}

/-- The function opens its frame and calls opcodeEqual with its own engine. -/
theorem asks (b : Stage p H layout rs sp g depth I start first [(48, 8, link)] cost s.mem)
    (code : Linked p I start (here, btcdAMD64OpcodeEqualVerify)) (user : Canonical p)
    (deep : 8 ≤ depth) (run : Runs here (sp + word 48) g s) (r0 : s.regs 0 = op)
    (r6 : s.regs 6 = vm) :
    CheckedArrives p s fun u => ∃ m,
      Kept p H layout sp g depth I start s.mem (saved op vm link) 0 m ∧
      Enters btcdAMD64OpcodeEqualBase (here + 37) sp g m u ∧ u.regs 6 = vm := by
  subst r0 r6
  have ex := code.1
  have h := b.kept
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_open user code h text run 48 40 [(48, 8, link)]
  go_put user code h text 64 8 (s.regs 3) rfl
  go_step text run []
  go_put user code h text 56 8 (s.regs 0) rfl
  go_step text run []
  go_put user code h text 88 8 (s.regs 6) rfl
  go_step text run []
  replace h := h.forget (l' := saved (s.regs 0) (s.regs 6) link) (by simp)
  exact ⟨h.below user deep, by dsimp only; decide, _, .refl, _, h,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl⟩

/-- After a comparison the function calls abstractVerify. -/
theorem passes
    (b : Stage p H layout rs sp g depth I start first (saved op vm link) cost s.mem)
    (code : Linked p I start (here, btcdAMD64OpcodeEqualVerify)) (user : Canonical p)
    (deep : 8 ≤ depth) (run : Runs (here + 37) sp g s) (nil : s.regs 0 = 0) :
    CheckedArrives p s fun u => Enters btcdAMD64AbstractVerifyBase (here + 62) sp g s.mem u ∧
      u.regs 0 = op ∧ u.regs 3 = vm ∧ u.regs 1 = 21 := by
  have ex := code.1
  have h := b.kept
  have text := code.now h.frame
  dsimp only at text ex
  have w56 := known% h 56 8 op
  have w88 := known% h 88 8 vm
  refine from_pc run.pc ?_
  go_step text run [nil]
  rw [ite_eq_right (by decide)]
  go_step text run [w56, w88]
  exact ⟨h.get user 56 8 (by decide), h.get user 88 8 (by decide), h.below user deep,
    by dsimp only; decide, _, .refl,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl, rfl, rfl⟩

/-- The function returns the error of opcodeEqual. -/
theorem fails (b : Stage p H layout rs sp g depth I start first [(48, 8, link)] cost s.mem)
    (code : Linked p I start (here, btcdAMD64OpcodeEqualVerify)) (user : Canonical p)
    (canonical : link.toNat < 2 ^ 47) (run : Runs (here + 37) sp g s) (bad : s.regs 0 ≠ 0) :
    CheckedArrives p s fun u => Runs link (sp + word 56) g u ∧ u.mem = s.mem ∧
      u.regs 0 = s.regs 0 := by
  have ex := code.1
  have k := b.kept
  have text := code.now k.frame
  dsimp only at text ex
  have ret := known% k 48 8 link
  refine from_pc run.pc ?_
  go_step text run []
  rw [ite_eq_left (by simpa using bad)]
  go_step text run [ret, BitVec.add_assoc]
  exact ⟨k.get user 40 8 (by decide), k.get user 48 8 (by decide),
    by rwa [show readLE s.mem (sp + 48#64) 8 = link from ret],
    ⟨ret, rfl, run.thread, run.low, run.high⟩⟩

/-- The function returns the result of abstractVerify. -/
theorem ends (b : Stage p H layout rs sp g depth I start first [(48, 8, link)] cost s.mem)
    (code : Linked p I start (here, btcdAMD64OpcodeEqualVerify)) (user : Canonical p)
    (canonical : link.toNat < 2 ^ 47) (run : Runs (here + 62) sp g s) :
    CheckedArrives p s fun u => Runs link (sp + word 56) g u ∧ u.mem = s.mem ∧
      u.regs 0 = s.regs 0 := by
  have ex := code.1
  have k := b.kept
  have text := code.now k.frame
  dsimp only at text ex
  have ret := known% k 48 8 link
  refine from_pc run.pc ?_
  go_step text run [ret, BitVec.add_assoc]
  exact ⟨k.get user 40 8 (by decide), k.get user 48 8 (by decide),
    by rwa [show readLE s.mem (sp + 48#64) 8 = link from ret],
    ⟨ret, rfl, run.thread, run.low, run.high⟩⟩

end BtcLean.Impl.ISA.X86.EqualVerify
