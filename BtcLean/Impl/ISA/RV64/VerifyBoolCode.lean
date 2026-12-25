import BtcLean.Impl.ISA.RV64.BoolPop
import BtcLean.Impl.ISA.RV64.FrameRun
import BtcLean.Impl.ISA.RV64.LoopError

/-!
  # The code of btcd's abstractVerify on RV64

  abstractVerify takes the opcode record, the engine and an error code. It pops
  a Boolean value. For a false value it joins the name of the opcode and a
  constant text, and returns a script error with that message.

  Checked claims:
  * The entry reaches PopBool with the main stack of the engine.
  * After PopBool, the function hands an error on, returns nil for a true value,
    or asks for the message.
  * After the message, it asks for the conversion of the error and returns it.
-/

namespace BtcLean.Impl.ISA.RV64.VerifyBool

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Segwit (puts)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 100000

variable {p : Permissions} {m : Memory} {r : Nat → Word} {sp ra entry vm : Word}

set_option hygiene false in
/-- Decode a stretch of abstractVerify. The numbers are its start and its
length. -/
macro "verify_piece " start:num len:num : tactic => `(tactic| (
  refine region_enter (isa_region btcdRV64AbstractVerify $start $len).property image
    run (by decide) rfl fun site eq mapped ex => ?_
  rv_block mapped))

/-- abstractVerify opens its frame, stores the record and the error code in its
argument slots and calls PopBool. -/
theorem opened (image : Mapped btcdRV64AbstractVerifyBase btcdRV64AbstractVerify m)
    (run : TextAccess p btcdRV64AbstractVerifyBase btcdRV64AbstractVerify.size)
    (stack : r 2 = sp + 72) (guard : DataAccess p.readable (r 27 + 16) 8)
    (room : (readLE m (r 27 + 16) 8).toNat < (sp + 72).toNat)
    (write : Span p.writable sp 120) (align : sp.toNat % 8 = 0) (byte : p.readable (r 11)) :
    CheckedArrives p ⟨btcdRV64AbstractVerifyBase, r, m⟩ (fun t =>
      t.pc = btcdRV64PopBoolBase ∧ t.regs 1 = btcdRV64AbstractVerifyBase + 54 ∧ t.regs 2 = sp ∧
        t.regs 27 = r 27 ∧ t.regs 10 = r 11 + 288 ∧
        t.mem = puts m sp [(0, 8, r 1), (0, 8, r 1), (80, 8, r 10), (96, 8, r 12)]) := by
  rw [show btcdRV64AbstractVerifyBase = btcdRV64AbstractVerifyBase + BitVec.ofNat 64 0 from rfl]
  verify_piece 0 54
  refine ⟨guard, ?_⟩
  rw [stack, ite_eq_left (by exact decide_eq_true room)]
  rv_block mapped
  frame_run mapped ex run write align [stack]
  refine ⟨byte_access byte, ?_⟩
  subst eq
  exact ⟨_, .refl, rfl, rfl, BitVec.add_zero _, rfl, rfl, rfl⟩

/-- An error of PopBool goes to the caller. -/
theorem refused (image : Mapped btcdRV64AbstractVerifyBase btcdRV64AbstractVerify m)
    (run : TextAccess p btcdRV64AbstractVerifyBase btcdRV64AbstractVerify.size)
    (stack : r 2 = sp) (link : readLE m sp 8 = ra) (read : DataAccess p.readable sp 8)
    (bad : r 11 ≠ 0) :
    CheckedArrives p ⟨btcdRV64AbstractVerifyBase + 54, r, m⟩ (fun t =>
      t.pc = ra &&& ~~~1 ∧ t.regs 2 = sp + 72 ∧ t.regs 27 = r 27 ∧ t.regs 10 = r 11 ∧
        t.mem = m) := by
  verify_piece 54 108
  rw [ite_eq_left (by simpa using bad)]
  rv_block mapped
  rw [stack, link]
  exact ⟨read, rfl, rfl, trivial⟩

/-- A true value gives nil. -/
theorem passed (image : Mapped btcdRV64AbstractVerifyBase btcdRV64AbstractVerify m)
    (run : TextAccess p btcdRV64AbstractVerifyBase btcdRV64AbstractVerify.size)
    (stack : r 2 = sp) (link : readLE m sp 8 = ra) (read : DataAccess p.readable sp 8)
    (fine : r 11 = 0) (yes : r 10 = 1) :
    CheckedArrives p ⟨btcdRV64AbstractVerifyBase + 54, r, m⟩ (fun t =>
      t.pc = ra &&& ~~~1 ∧ t.regs 2 = sp + 72 ∧ t.regs 27 = r 27 ∧ t.regs 10 = 0 ∧
        t.mem = m) := by
  verify_piece 54 108
  rw [fine, ite_eq_right (by decide)]
  rv_block mapped
  rw [yes, ite_eq_right (by decide)]
  rv_block mapped
  rw [stack, link]
  exact ⟨read, rfl, rfl, trivial⟩

/-- A false value leads to the concatenation of the name and the text. -/
theorem asks (image : Mapped btcdRV64AbstractVerifyBase btcdRV64AbstractVerify m)
    (run : TextAccess p btcdRV64AbstractVerifyBase btcdRV64AbstractVerify.size)
    (stack : r 2 = sp) (fine : r 11 = 0) (no : r 10 = 0)
    (saved : readLE m (sp + 80) 8 = entry) (read : DataAccess p.readable (sp + 80) 8)
    (name : DataAccess p.readable (entry + 8) 8) (size : DataAccess p.readable (entry + 16) 8) :
    CheckedArrives p ⟨btcdRV64AbstractVerifyBase + 54, r, m⟩ (fun t =>
      t.pc = btcdRV64ConcatString2TrampolineBase ∧
        t.regs 1 = btcdRV64AbstractVerifyBase + 106 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
        t.regs 10 = 0 ∧ t.regs 11 = readLE m (entry + 8) 8 ∧
        t.regs 12 = readLE m (entry + 16) 8 ∧ t.regs 13 = btcdRV64VerifyFailedBase ∧
        t.regs 14 = 7 ∧ t.mem = m) := by
  verify_piece 54 108
  rw [fine, ite_eq_right (by decide)]
  rv_block mapped
  rw [no, ite_eq_left (by decide)]
  rv_block mapped
  rw [stack, saved]
  refine ⟨read, name, size, ?_⟩
  subst eq
  exact ⟨_, .refl, rfl, rfl, stack, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The stores of the error value and the call of the conversion. -/
theorem fills (image : Mapped btcdRV64AbstractVerifyBase btcdRV64AbstractVerify m)
    (run : TextAccess p btcdRV64AbstractVerifyBase btcdRV64AbstractVerify.size)
    (stack : r 2 = sp) (write : Span p.writable sp 120) (align : sp.toNat % 8 = 0)
    (read : Span p.readable sp 120) :
    CheckedArrives p ⟨btcdRV64AbstractVerifyBase + 106, r, m⟩ (fun t =>
      t.pc = btcdRV64ConvTTrampolineBase ∧ t.regs 1 = btcdRV64AbstractVerifyBase + 128 ∧
        t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 10 = btcdRV64ScriptErrorTypeBase ∧
        t.regs 11 = sp + 48 ∧
        ∃ a b c, t.mem = puts m sp [(48, 8, a), (56, 8, b), (64, 8, c)]) := by
  verify_piece 106 56
  frame_run mapped ex read write align [stack]
  subst eq
  exact ⟨_, .refl, rfl, rfl, stack, rfl, rfl, rfl, _, _, _, rfl⟩

/-- After the conversion abstractVerify returns the error. -/
theorem fails (image : Mapped btcdRV64AbstractVerifyBase btcdRV64AbstractVerify m)
    (run : TextAccess p btcdRV64AbstractVerifyBase btcdRV64AbstractVerify.size)
    (stack : r 2 = sp) (link : readLE m sp 8 = ra) (read : DataAccess p.readable sp 8) :
    CheckedArrives p ⟨btcdRV64AbstractVerifyBase + 128, r, m⟩ (fun t =>
      t.pc = ra &&& ~~~1 ∧ t.regs 2 = sp + 72 ∧ t.regs 27 = r 27 ∧
        t.regs 10 = btcdRV64ErrorITabBase ∧ t.mem = m) := by
  verify_piece 128 20
  rw [stack, link]
  subst eq
  exact ⟨read, rfl, rfl, trivial, rfl, trivial⟩

end BtcLean.Impl.ISA.RV64.VerifyBool
