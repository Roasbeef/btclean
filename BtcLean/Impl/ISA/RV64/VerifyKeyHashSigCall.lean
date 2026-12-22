import BtcLean.Impl.ISA.RV64.VerifyKeyHashSigFrame

/-!
  # The reached RV64 signature helper call

  The handler's data and register state come from the reached interpreter.
  All stores precede the jump to the linked EvalChecksig. The observed
  checker value is still a word in the frame at this boundary.

  Checked claims:
  * The inverse of three used for stack depth survives this step.
  * Both vectors, the script range end and the live arguments reach the pinned helper.
  * The checked stores preserve the interpreter and verifier frames.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open Verify (child)
open VerifyWitness (sp away)
open VerifySequencePool (permissions)
open VerifySequenceFixture (readable writable access)
open Tokenizer (word)

set_option maxRecDepth 65536

variable {r : Nat → Word} {m : Memory}

open VerifySequenceFixture (kept live)
open Core.SequencePool (reader)

variable {sig hash signature key : List UInt8} {ptr address array fresh : Word}
  {x z v w u y t : State} {one two three : Memory}
open Eval.Dup (LoopRegs)
open BtcLean.Impl.ISA.TokenizerImages

variable {s a b c out : State} {fourth : Memory}

open Core.SequencePool (headers payload)
open VerifySequencePool (respond)
open BtcLean.Impl.ISA.SpendImages
open Scan (Framed)
open Eval.Payload.Sequence (protectSpan)
open Core.StackItems (regionSpan)

open Eval.Payload.Sequence (protect retain retainedSpan Store Registers)
open Core.StackItems (prior)
open Eval.Payload (Kept)
open Eval.Payload.Sequence (during duringSpan)
open VerifySequenceFixture (imageIndex executable ordered)
open EngineWitness (Segment)
open Core.StackItems (Items)
open Tokenizer (Keeps)

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The linked call includes the actual code image, argument values,
link and the active stack in the same reached memory. -/
structure AtSigCall (hash signature key : List UInt8) (ptr address array : Word)
    (s t : State) (ctx : LoopFrame := plainLoop) : Prop where
  /-- The last opcode entered this handler with both items still resident. -/
  entry : Entered hash [(ptr, signature), (address, key)] array 4 4 (0x10000 + 25) 172 2240 s ctx
  /-- The call follows the handler by checked local steps. -/
  trace : CheckedTrace permissions s t
  /-- All ten arguments and the continuation come from this execution. -/
  args : SigArgs s.mem array (s.regs 21) t
  /-- The entire signature helper is loaded at the reached target. -/
  image : Text.Mapped t.pc coreRV64EvalCheckSig t.mem
  /-- The target is executable under the original permission map. -/
  exec : TextAccess permissions t.pc coreRV64EvalCheckSig.size
  /-- The interpreter and verifier retain the two input vectors and live fields. -/
  active : Active hash [(ptr, signature), (address, key)] array 4 4 (0x10000 + 25) t ctx
  /-- Setup writes exactly the two outgoing pointers and the result byte. -/
  mem : t.mem = sigMemory s.mem
  /-- The active interpreter registers remain available across setup. -/
  preserved : LoopRegs s.regs t.regs
  /-- The caller keeps the inverse of three loaded by the selector. -/
  inverse : t.regs 20 = 0xaaaaaaaaaaaaaaab

/-- The loaded status pointer and preserved caller suffice to transfer
both operands and the actual spilled arguments to EvalChecksig. -/
theorem Entered.invokeWith {ctx : LoopFrame}
    (h : Entered hash [(ptr, signature), (address, key)] array 4 4 (0x10000 + 25) 172 2240 s ctx)
    (size : hash.length = 20)
    (statusAt : ∀ r, ctx.caller r s.mem → r 16 = 0x4000)
    (retainCaller : ∀ r, ctx.caller r s.mem → ctx.caller r (sigMemory s.mem)) :
    ∃ t, AtSigCall hash signature key ptr address array s t ctx := by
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

/-- The checked selector and call setup take the two original
operands to EvalChecksig with the observed caller arguments. -/
theorem Entered.invoke
    (h : Entered hash [(ptr, signature), (address, key)] array 4 4 (0x10000 + 25) 172 2240 s)
    (size : hash.length = 20) :
    ∃ t, AtSigCall hash signature key ptr address array s t := by
  refine h.invokeWith size ?_ ?_
  · intro r caller
    obtain ⟨_, call, rfl⟩ := caller.call
    exact call.2.2.2.2.2.2.2.2.1
  intro r caller
  apply caller.change
  intro a fit before gap
  exact sigMemory_read _ (callerAway fit before gap (by decide))
    (callerAway fit before gap (by decide))

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
