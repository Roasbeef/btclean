import BtcLean.Impl.ISA.X86.VerifyUnlockFlagStack
import BtcLean.Impl.ISA.X86.VerifyCopyPair

/-!
  # The P2SH bit at the scriptSig return

  The verifier reloads the same flag word that it saved on
  entry, including the consensus bits outside the P2SH mask.

  Checked claims:
  * When P2SH is disabled the unchanged pair reaches the second call setup.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Secp256k1
open Eval.Consensus (argument)
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {s t u v w first entry middle signed result : State}
  {flags : Script.Flags} {signature key : List UInt8} {m : Memory}
  {array ptr address slot pc link : Word} {ok : Bool}

open BtcLean.Impl.ISA.SpendImages
open Core.SequencePool (headers)
open BtcLean.Impl.ISA.Scan (Framed)
variable {sig pk : List UInt8} {empty : Bool}

/-- The actual saved flag word selects the caller's P2SH branch. -/
theorem FlagStack.selected (h : FlagStack flags signature key ptr address m t) :
    (readLE t.mem (sp + 1960#64) 4).truncate 32 &&& 1 = if flags.p2sh then 1 else 0 := by
  rw [h.args.2.2.2.1.2.2.2.1]
  exact (flagRegisters.push flags).2.2

/-- When no backup is needed, VerifyScript retains the pair and
stores zero as its P2SH choice before setting up the second call. -/
theorem FlagStack.skip
    (h : FlagStack flags signature key ptr address (flagMemory m empty sig pk) t)
    (small : pk.length ≤ 10000) (off : flags.p2sh = false) :
    ∃ u, CheckedTrace permissions t u ∧ u.pc = coreAMD64VerifyScriptBase + 408 ∧
      u.fsBase = 0x6000 ∧ Live sp (registers 9) u.regs ∧
      Framed t.mem u.mem sp 1920 ∧ (readLE u.mem (sp + 1896#64) 4).truncate 32 = 0 := by
  let supplied : Core.CallerMemory (BitVec 64) := ⟨Core.SequenceWitness.install m empty⟩
  have ctx := Split.context (sig := sig) small
  have code : Mapped coreAMD64VerifyScriptBase part t.mem :=
    h.frame.2 ctx.text ctx.exec (held (by decide +kernel))
  have bit := h.selected
  rw [off] at bit
  have run := skipBackupBit (f := t.flags) (fs := t.fsBase) code
    (stackPrefix ctx.safe (by decide)) ctx.read ctx.write h.regs.1 h.regs.2 h.ok bit ctx.exec
  rw [← h.pc] at run
  obtain ⟨_, u, path, pc, thread, regs, frame, saved⟩ := run
  rw [h.args.2.1] at regs
  exact ⟨u, path, pc, thread.trans h.args.1, regs, frame, saved⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
