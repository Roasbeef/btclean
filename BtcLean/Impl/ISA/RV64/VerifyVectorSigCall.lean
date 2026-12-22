import BtcLean.Impl.ISA.RV64.VerifyKeyHashSigCall
import BtcLean.Impl.ISA.RV64.VerifyVectorSigFrame
import BtcLean.Impl.ISA.RV64.VerifyVectorSigSelect

/-!
  # The linked CHECKSIG call on vectors with optional allocations

  Checked claims:
  * Every argument and the helper code come from the same checked machine state.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)

set_option maxRecDepth 65536

variable {r : Nat → Word}
open VerifySequenceFixture (kept)
variable {hash signature key : List UInt8} {ptr address array : Word} {u t : State}
open Eval.Dup (LoopRegs)
open BtcLean.Impl.ISA.TokenizerImages
variable {s a : State}
open BtcLean.Impl.ISA.SpendImages
open VerifySequenceFixture (imageIndex executable)
variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The linked call includes the actual code image, argument values,
link and the active stack in the same reached memory. -/
structure VectorAtSigCall (hash signature key : List UInt8) (ptr address array : Word)
    (s t : State) (ctx : LoopFrame := plainLoop) : Prop where
  /-- The last opcode entered this handler with both items still resident. -/
  entry : VectorEntered hash [(ptr, signature), (address, key)] array 4 4 (0x10000 + 25) 172
    2240 s ctx
  /-- The call follows the handler by checked local steps. -/
  trace : CheckedTrace permissions s t
  /-- All ten arguments and the continuation come from this execution. -/
  args : SigArgs s.mem array (s.regs 21) t
  /-- The entire signature helper is loaded at the reached target. -/
  image : Text.Mapped t.pc coreRV64EvalCheckSig t.mem
  /-- The target is executable under the original permission map. -/
  exec : TextAccess permissions t.pc coreRV64EvalCheckSig.size
  /-- The interpreter and verifier retain the two input vectors and live fields. -/
  active : VectorActive hash [(ptr, signature), (address, key)] array 4 4 (0x10000 + 25) t ctx
  /-- Setup writes exactly the two outgoing pointers and the result byte. -/
  mem : t.mem = sigMemory s.mem
  /-- The active interpreter registers remain available across setup. -/
  preserved : LoopRegs s.regs t.regs
  /-- The caller keeps the inverse of three loaded by the selector. -/
  inverse : t.regs 20 = 0xaaaaaaaaaaaaaaab

/-- The loaded status pointer and preserved caller suffice to transfer
both operands and the actual spilled arguments to EvalChecksig. -/
theorem VectorEntered.invokeWith {ctx : LoopFrame}
    (h : VectorEntered hash [(ptr, signature), (address, key)] array 4 4 (0x10000 + 25) 172
      2240 s ctx)
    (size : hash.length = 20)
    (statusAt : ∀ r, ctx.caller r s.mem → r 16 = 0x4000)
    (retainCaller : ∀ r, ctx.caller r s.mem → ctx.caller r (sigMemory s.mem)) :
    ∃ t, VectorAtSigCall hash signature key ptr address array s t ctx := by
  obtain ⟨u, path, pc, head, length, inv, kept, mem⟩ := h.selectSig size
  have old := h.2.2.2.2.2
  have state := old.preserved mem kept
  obtain ⟨r, _, _, caller, regs⟩ := state.caller
  have status := statusAt r (mem ▸ caller)
  obtain ⟨code, ex⟩ := state.image.interpreter size
  obtain ⟨a, steps, site, values, save, written⟩ :=
    sigSetup code ex regs.1.1 head length (regs.1.2.2.2.2.2.trans status)
  rw [← pc] at steps
  have mapped := ((state.image.trace steps).interpreter size).1
  rw [written] at mapped
  obtain ⟨t, jump, args, hold, same⟩ :=
    sigJump mapped ex ((save.1 2 (by decide)).trans regs.1.1)
      ((save.1 27 (by decide)).trans regs.2.2.2.2) values
  rw [← written, ← site] at jump
  have all := (path.trans steps).trans jump
  have intact : LoopRegs s.regs t.regs :=
    fun j hj => (hold.1 j hj).trans ((save.1 j hj).trans (kept j hj))
  rw [mem] at same
  rw [mem, save.1 21 (by decide), kept 21 (by decide)] at args
  have active := old.sigFrameWith all intact same (fun r kept => same.symm ▸ retainCaller r kept)
  refine ⟨t, h, all, args, ?_, ?_, active, same, intact,
    hold.2.trans (save.2.trans inv)⟩
  · rw [args.1]
    exact active.image.mapped size (imageIndex coreRV64EvalCheckSigBase) rfl (by decide +kernel)
  rw [args.1]
  exact executable .checkSig (by decide +kernel)

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
