import BtcLean.Impl.ISA.RV64.VerifyBackupDerExit
import BtcLean.Impl.ISA.RV64.VerifyBackupPairCleanup

/-!
  # The public RV64 return with SIG_DER

  A nonempty signature with invalid strict encoding fails before the
  signature checker method. VerifyScript frees any optional P2SH copy
  and both original unlocking operands before returning to its caller.

  Checked claims:
  * Both branches restore the original calling convention at the linked RET.
  * The result register is zero and the caller's public error word is 23.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.SpendImages
open VerifyWitness (sp away)
open VerifySequencePool (permissions respond)
open VerifySequenceFixture (live)
open Verify
open BtcLean.Script (Flags)

set_option maxRecDepth 65536

variable {s t u v w z out call reply result : State}
  {sig hash left right : List UInt8} {flags : Flags}
  {array ptr address fresh : Word}

open KeyHash (HandlerHistory Decided AfterPair)
open Core.SequencePool (headers)
open VerifySequenceFixture (kept releases)
open Tokenizer (Keeps)

/-- The verifier releases its saved vector and both active items, then
returns zero with the public SIG_DER code to the original caller. -/
def DerReturned (flags : Flags) (left right : List UInt8) (ptr address array : Word)
    (out result : State) : Prop :=
  ∃ start back, Unwind flags left right out start ∧
    StackDeleted permissions live respond coreRV64VerifyScriptBase sp array 4
      [(ptr, left), (address, right)] start back ∧
    Returns permissions back (· = result) ∧
    result.pc = registers flags 1 ∧ GetOp.Restored (registers flags) result.regs ∧
    result.regs 10 = 0 ∧ (readLE result.mem 0x4000 4).truncate 32 = 23 ∧
    Keeps live out.mem result.mem

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The failed interpreter return leads to the public return after
releasing any saved copy and the complete two-item main stack. -/
theorem DerExit.finish (failure : DerExit flags hash left right ptr address array s v out)
    (size : hash.length = 20) :
    ∃ result, DerReturned flags left right ptr address array out result := by
  obtain ⟨_, pc, no, caller, restored, image, status, stack, _⟩ := failure
  obtain ⟨env, start, path, entry, leave, mem⟩ :=
    caller.unwind pc no restored image size
  rw [← mem] at env stack
  obtain ⟨back, drop, before, result, trace, ret, step, link, restore, zero, same⟩ :=
    finishPair env entry leave stack
  rw [mem] at same
  refine ⟨result, start, back, path, drop, ⟨before, result, trace, ret, step, rfl⟩,
    link, restore, zero, ?_, same⟩
  rw [same.read (show Span live 0x4000 4 from kept (by decide))]
  exact status

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
