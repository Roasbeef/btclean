import BtcLean.Impl.ISA.RV64.VerifyKeyHashPushCaller

/-!
  # The RV64 legacy deletion call

  The builder returns a script object in the first argument register.
  The helper moves it to the second register and passes the original
  locking object in the first. Both objects remain in the same memory.

  Checked claims:
  * The reached deletion call has both canonical objects and the saved frame.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access imageIndex executable)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {n width : Nat}
  {ptr address array : Word} {script hash signature key : List UInt8}
  {s t u v w x y z b : State}

open Core.SequencePool (signatureBuffer)

variable {data : Word} {out : State}

variable [room : StackRoom (BitVec 64)]

/-- The helper passes its two local scripts to the linked deletion
routine and keeps the active interpreter arguments in saved registers. -/
structure AtDelete (array : Word) (s t : State) (bits : Word := 0) : Prop where
  /-- The call uses the original instruction and permission checks. -/
  trace : CheckedTrace permissions s t
  /-- The callee starts at the linked address. -/
  pc : t.pc = coreRV64FindAndDeleteBase
  /-- The link returns to the original signature helper. -/
  link : t.regs 1 = coreRV64EvalCheckSigBase + 396
  /-- The first script is the locking program and the second the signature push. -/
  args : t.regs 10 = checkFrame + 56 ∧ t.regs 11 = pushObject
  /-- The caller preserves the helper's nonvolatile arguments. -/
  live : CheckLive array t.regs bits
  /-- The two global registers remain unchanged. -/
  globals : t.regs 3 = s.regs 3 ∧ t.regs 4 = s.regs 4
  /-- Argument setup leaves every byte in place. -/
  mem : t.mem = s.mem

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- Every returning builder path makes the same linked call with the
actual locking object and newly returned signature object. -/
theorem ScriptPush.invoke {ctx : LoopFrame}
    (h : ScriptPush script signature key ptr address array data t b out ctx)
    (size : script.length ≤ 10000) : ∃ z, AtDelete array out z ctx.flags := by
  have code := h.pushed.image.mapped size (imageIndex coreRV64EvalCheckSigBase)
    rfl (by decide +kernel)
  have ex := executable .checkSig (by decide +kernel)
  have live := h.built.liveRegs.restored h.pushed.regs.1
  have run : CheckedArrives permissions
      ⟨coreRV64EvalCheckSigBase + 388, out.regs, out.mem⟩ (fun z =>
        z.pc = coreRV64FindAndDeleteBase ∧ z.regs 1 = coreRV64EvalCheckSigBase + 396 ∧
        z.regs 10 = checkFrame + 56 ∧ z.regs 11 = pushObject ∧ CheckLive array z.regs ctx.flags ∧
        z.regs 3 = out.regs 3 ∧ z.regs 4 = out.regs 4 ∧ z.mem = out.mem) := by
    rv_window code ex
    refine ⟨_, .refl, rfl, rfl, ?_, h.pushed.regs.2, ?_, rfl, rfl, rfl⟩
    · exact congrArg (· + 56) live.1
    obtain ⟨top, a, b, c, d, e, f, g, j⟩ := live
    exact ⟨top, a, b, c, d, e, f, g, j⟩
  rw [← h.pushed.pc] at run
  obtain ⟨z, path, pc, link, first, second, saved, gp, tp, mem⟩ := run
  exact ⟨z, path, pc, link, ⟨first, second⟩, saved, ⟨gp, tp⟩, mem⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
