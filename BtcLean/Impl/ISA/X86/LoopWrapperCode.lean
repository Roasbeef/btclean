import BtcLean.Impl.ISA.X86.LoopStepCode

/-!
  # The code of btcd's Execute on x86-64

  Execute calls the loop if the version of the engine is zero and the engine has
  no callback. The frame has 8 bytes and the saved frame pointer.

  Checked claims:
  * Execute calls the loop, and it returns the result of the loop.
-/

namespace BtcLean.Impl.ISA.X86.Loop.Wrapper

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Segwit (puts)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {p : Permissions} {sp g vm : Word} {s : State}

private theorem down : sp + 18446744073709551608#64 = sp - 8 := by
  rw [BitVec.sub_eq_add_neg]
  rfl

/-- Execute opens its frame at `sp` and calls the loop. -/
theorem opened (code : Mapped btcdAMD64ExecuteBase btcdAMD64Execute s.mem)
    (ex : UserSpan p.executable btcdAMD64ExecuteBase btcdAMD64Execute.size)
    (run : Runs btcdAMD64ExecuteBase (sp + 16) g s) (write : UserSpan p.writable sp 16)
    (guard : UserSpan p.readable (g + 16) 8)
    (room : (readLE s.mem (g + 16) 8).toNat < (sp + 16).toNat)
    (below : UserSpan p.writable (sp - 8) 8) (self : s.regs 0 = vm)
    (read : UserSpan p.readable vm 440)
    (version : readLE (puts s.mem sp [(8, 8, s.regs 5)]) (vm + 80) 2 = 0)
    (callback : readLE (puts s.mem sp [(8, 8, s.regs 5)]) (vm + 432) 8 = 0) :
    CheckedArrives p s fun t =>
      Enters btcdAMD64ExecuteLoopBase (btcdAMD64ExecuteBase + word 48) sp g
        (puts s.mem sp [(8, 8, s.regs 5)]) t ∧ t.regs 0 = vm := by
  have stack := run.stack
  have thread := run.thread
  refine from_pc run.pc ?_
  x86_block code
  x86_norm [stack, thread]
  refine ⟨guard, ?_⟩
  erw [ite_eq_right (Execute.above room)]
  x86_block code
  x86_norm [stack]
  refine store_next code ex (write.field 8 8 (by decide)) fun code => ?_
  x86_block code
  x86_norm [self]
  refine ⟨read.field 80 2 (by decide), ?_⟩
  erw [version]
  rw [ite_eq_right (by decide)]
  x86_block code
  x86_norm [self]
  refine ⟨read.field 432 8 (by decide), ?_⟩
  erw [callback]
  rw [ite_eq_left (by decide)]
  x86_block code
  x86_norm [stack]
  rw [down]
  exact ⟨below, by dsimp only; decide, _, .refl,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, self⟩

/-- Execute returns the result of the loop. -/
theorem leaves (code : Mapped btcdAMD64ExecuteBase btcdAMD64Execute s.mem)
    (ex : UserSpan p.executable btcdAMD64ExecuteBase btcdAMD64Execute.size)
    (run : Runs (btcdAMD64ExecuteBase + word 48) sp g s) (read : UserSpan p.readable sp 24)
    (canonical : (readLE s.mem (sp + word 16) 8).toNat < 2 ^ 47) :
    CheckedArrives p s fun t => Runs (readLE s.mem (sp + word 16) 8) (sp + word 24) g t ∧
      t.regs 0 = s.regs 0 ∧ t.mem = s.mem := by
  have stack := run.stack
  refine from_pc run.pc ?_
  x86_block code
  x86_norm [stack]
  exact ⟨read.field 8 8 (by decide), read.field 16 8 (by decide), canonical,
    ⟨rfl, rfl, run.thread, run.low, run.high⟩⟩

end BtcLean.Impl.ISA.X86.Loop.Wrapper
