import BtcLean.Impl.ISA.RV64.TimeBlocks
import BtcLean.Impl.ISA.StackImages

/-!
  # The code of an opcode function of btcd that ends with abstractVerify on RV64

  Such a function calls the function of another opcode. If that returns nil, it
  calls abstractVerify with its own error code.

  Checked claims:
  * The function for OP_NUMEQUALVERIFY has this shape. It calls the function for
    OP_NUMEQUAL and uses the error code 22.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.Arithmetic BtcLean.Impl.ISA.RV64.Timelock
open BtcLean.Impl.ISA.Segwit (puts)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

/-- The blocks of the function at `base` between its calls. It calls `first`,
and `code` is its error code. -/
structure ThenVerifyCode (p : Permissions) (base : Word) (img : Array (BitVec 8))
    (first code : Word) : Prop where
  /-- It saves the engine and the opcode record and passes its arguments on. -/
  opens : ∀ {r : Nat → Word} {m : Memory} {f : Word}, Mapped base img m →
    r 2 = f + word 48 → DataAccess p.readable (r 27 + 16) 8 →
    (readLE m (r 27 + 16) 8).toNat < (f + word 48).toNat →
    Span p.readable f 96 → Span p.writable f 96 → f.toNat % 8 = 0 →
    CheckedArrives p ⟨base, r, m⟩ fun t => t.pc = first ∧ t.regs 1 = base + word 54 ∧
      t.regs 2 = f ∧ t.regs 27 = r 27 ∧ (∀ i ∈ [10, 11, 12, 13, 14], t.regs i = r i) ∧
      t.mem = puts m f [(0, 8, r 1), (0, 8, r 1), (64, 8, r 11), (56, 8, r 10), (88, 8, r 14)]
  /-- It returns the error of the first function. -/
  refuse : ∀ {r : Nat → Word} {m : Memory} {f : Word}, Mapped base img m → r 2 = f →
    r 10 ≠ 0 → readLE m f 8 &&& ~~~1 = readLE m f 8 → Span p.readable f 96 → f.toNat % 8 = 0 →
    CheckedArrives p ⟨base + word 54, r, m⟩ fun t => t.pc = readLE m f 8 ∧
      t.regs 2 = f + word 48 ∧ t.regs 27 = r 27 ∧ t.regs 10 = r 10 ∧ t.mem = m
  /-- It calls abstractVerify. -/
  verify : ∀ {r : Nat → Word} {m : Memory} {f : Word}, Mapped base img m → r 2 = f →
    r 10 = 0 → Span p.readable f 96 → f.toNat % 8 = 0 →
    CheckedArrives p ⟨base + word 54, r, m⟩ fun t => t.pc = btcdRV64AbstractVerifyBase ∧
      t.regs 1 = base + word 68 ∧ t.regs 2 = f ∧ t.regs 27 = r 27 ∧
      t.regs 10 = readLE m (f + word 56) 8 ∧ t.regs 11 = readLE m (f + word 88) 8 ∧
      t.regs 12 = code ∧ t.mem = m
  /-- It returns the result of abstractVerify. -/
  leave : ∀ {r : Nat → Word} {m : Memory} {f : Word}, Mapped base img m → r 2 = f →
    readLE m f 8 &&& ~~~1 = readLE m f 8 → Span p.readable f 96 → f.toNat % 8 = 0 →
    CheckedArrives p ⟨base + word 68, r, m⟩ fun t => t.pc = readLE m f 8 ∧
      t.regs 2 = f + word 48 ∧ t.regs 27 = r 27 ∧ t.regs 10 = r 10 ∧ t.mem = m
  /-- The return addresses are even. -/
  even : (base + word 54) &&& ~~~1 = base + word 54 ∧ (base + word 68) &&& ~~~1 = base + word 68

variable {p : Permissions}

set_option hygiene false in
/-- Close the frame of 48 bytes. -/
macro (name := verifyReturn) "verify_return" : tactic => `(tactic| (
  rw [stack]
  have load := Spend.rvSlot (off := 0) (n := 8) read align (by decide) (by decide) (by decide)
  rw [show f + 0 = f from BitVec.add_zero _] at load
  exact ⟨load, even, rfl, trivial⟩))

/-- The code of OP_NUMEQUALVERIFY. -/
theorem numEqualVerify_code
    (run : TextAccess p btcdRV64OpNumEqualVerifyBase btcdRV64OpNumEqualVerify.size) :
    ThenVerifyCode p btcdRV64OpNumEqualVerifyBase btcdRV64OpNumEqualVerify
      btcdRV64OpNumEqualBase 22 where
  opens := by
    intro r m f image stack guard room read write align
    replace stack : r 2 = f + 48#64 := stack
    replace room : (readLE m (r 27 + 16) 8).toNat < (f + 48#64).toNat := room
    rw [show btcdRV64OpNumEqualVerifyBase =
      btcdRV64OpNumEqualVerifyBase + BitVec.ofNat 64 0 from rfl]
    numeric_piece btcdRV64OpNumEqualVerify btcdRV64OpNumEqualVerifyBase 0 54
    refine ⟨guard, ?_⟩
    rw [stack, ite_eq_left (by exact decide_eq_true room)]
    rv_block mapped
    frame_run mapped ex read write align [stack]
    subst eq
    exact ⟨_, .refl, rfl, rfl, BitVec.add_zero _, rfl, by simp [put], by simp [puts, word]⟩
  refuse := by
    intro r m f image stack bad even read align
    numeric_piece btcdRV64OpNumEqualVerify btcdRV64OpNumEqualVerifyBase 54 22
    rw [ite_eq_left (by simpa using bad)]
    rv_block mapped
    verify_return
  verify := by
    intro r m f image stack nil read align
    numeric_piece btcdRV64OpNumEqualVerify btcdRV64OpNumEqualVerifyBase 54 22
    rw [ite_eq_right (by simp [nil])]
    rv_block mapped
    frame_run mapped ex read write align [stack]
    subst eq
    exact ⟨_, .refl, rfl, rfl, stack, rfl, rfl, rfl, rfl, rfl⟩
  leave := by
    intro r m f image stack even read align
    numeric_piece btcdRV64OpNumEqualVerify btcdRV64OpNumEqualVerifyBase 68 8
    verify_return
  even := by constructor <;> decide

end BtcLean.Impl.ISA.RV64.Loop
