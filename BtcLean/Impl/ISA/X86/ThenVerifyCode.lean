import BtcLean.Impl.ISA.HandlerImages
import BtcLean.Impl.ISA.StackImages
import BtcLean.Impl.ISA.X86.GoPrologue

/-!
  # The code of an opcode function of btcd that ends with abstractVerify on x86-64

  Such a function calls the function of another opcode. If that returns nil, it
  calls abstractVerify with its own error code.

  Checked claims:
  * The function for OP_NUMEQUALVERIFY has this shape. It calls the function for
    OP_NUMEQUAL and uses the error code 22.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

/-- The blocks of the function at `base` between its calls. It calls `first`,
and `code` is its error code. -/
structure ThenVerifyCode (p : Permissions) (base : Word) (img : Array (BitVec 8))
    (first code : Word) : Prop where
  /-- It saves the engine and the opcode record and passes its arguments on. -/
  opens : ∀ {H : GoHeap} {I : Word → Prop} {sp g link : Word} {depth : Nat} {start m : Memory}
      {s : State}, Linked p I start (base, img) →
    Kept p H ⟨48, 40⟩ sp g depth I start m [(48, 8, link)] 0 s.mem → 8 ≤ depth →
    Runs base (sp + word 48) g s →
    CheckedArrives p s fun u => ∃ heap,
      Kept p H ⟨48, 40⟩ sp g depth I start m
        [(88, 8, s.regs 6), (56, 8, s.regs 0), (48, 8, link)] 0 heap ∧
      Enters first (base + word 37) sp g heap u ∧ ∀ i ∈ [0, 1, 3, 6, 7], u.regs i = s.regs i
  /-- It returns the error of the first function. -/
  refuse : ∀ {sp g : Word} {s : State}, Mapped base img s.mem →
    UserSpan p.executable base img.size → UserSpan p.readable sp 96 →
    Runs (base + word 37) sp g s → (readLE s.mem (sp + word 48) 8).toNat < 2 ^ 47 →
    s.regs 0 ≠ 0 → CheckedArrives p s fun u =>
      Runs (readLE s.mem (sp + word 48) 8) (sp + word 56) g u ∧ u.mem = s.mem ∧
        u.regs 0 = s.regs 0
  /-- It calls abstractVerify. -/
  verify : ∀ {sp g : Word} {s : State}, Mapped base img s.mem →
    UserSpan p.executable base img.size → UserSpan p.readable sp 96 →
    UserSpan p.writable (sp - 8) 8 → Runs (base + word 37) sp g s → s.regs 0 = 0 →
    CheckedArrives p s fun u =>
      Enters btcdAMD64AbstractVerifyBase (base + word 62) sp g s.mem u ∧
        u.regs 0 = readLE s.mem (sp + word 56) 8 ∧ u.regs 3 = readLE s.mem (sp + word 88) 8 ∧
        u.regs 1 = code
  /-- It returns the result of abstractVerify. -/
  leave : ∀ {sp g : Word} {s : State}, Mapped base img s.mem →
    UserSpan p.executable base img.size → UserSpan p.readable sp 96 →
    Runs (base + word 62) sp g s → (readLE s.mem (sp + word 48) 8).toNat < 2 ^ 47 →
    CheckedArrives p s fun u =>
      Runs (readLE s.mem (sp + word 48) 8) (sp + word 56) g u ∧ u.mem = s.mem ∧
        u.regs 0 = s.regs 0
  /-- The return addresses are canonical. -/
  canonical : (base + word 37).toNat < 2 ^ 47 ∧ (base + word 62).toNat < 2 ^ 47

variable {p : Permissions}

/-- The code of OP_NUMEQUALVERIFY. -/
theorem numEqualVerify_code (user : Canonical p) :
    ThenVerifyCode p btcdAMD64OpNumEqualVerifyBase btcdAMD64OpNumEqualVerify
      btcdAMD64OpNumEqualBase 22 where
  opens := by
    intro H I sp g link depth start m s code h deep run
    have ex := code.1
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
    refine ⟨h.below user deep, by dsimp only; decide, _, .refl, _, h.forget ?_,
      ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, ?_⟩
    · repeat refine List.forall_mem_cons.mpr ⟨by field_mem, ?_⟩
      exact List.forall_mem_nil _
    · simp [put]
  refuse := by
    intro sp g s text ex read run canonical bad
    refine from_pc run.pc ?_
    go_step text run []
    rw [ite_eq_left (by simpa using bad)]
    go_step text run [BitVec.add_assoc]
    exact ⟨read.field 40 8 (by decide), read.field 48 8 (by decide), canonical,
      ⟨rfl, rfl, run.thread, run.low, run.high⟩⟩
  verify := by
    intro sp g s text ex read write run nil
    refine from_pc run.pc ?_
    go_step text run [nil]
    simp only [beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    go_step text run []
    exact ⟨read.field 56 8 (by decide), read.field 88 8 (by decide), write,
      by dsimp only; decide, _, .refl,
      ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl, rfl, rfl⟩
  leave := by
    intro sp g s text ex read run canonical
    refine from_pc run.pc ?_
    go_step text run [BitVec.add_assoc]
    exact ⟨read.field 40 8 (by decide), read.field 48 8 (by decide), canonical,
      ⟨rfl, rfl, run.thread, run.low, run.high⟩⟩
  canonical := by constructor <;> decide

end BtcLean.Impl.ISA.X86.Loop
