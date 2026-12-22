import BtcLean.Impl.ISA.X86.VerifyUnlockFlagBackupEither

/-!
  # The second EvalScript CALL under the original consensus flags

  After the join the verifier initializes a fresh execution
  record. Its writes miss both vector headers, the retained
  allocations and the saved flag and witness slots.

  Checked claims:
  * The checked second CALL pushes +523 and passes the original flag word.
  * Both vector states, the counter and the caller frame remain available.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Core
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {second : Bool} {b c s t u v : State} {ptr : Word} {n : Nat}

open VerifyWitness (low)
open BtcLean.Impl.ISA.Scan (Framed)

variable {flags : Script.Flags} {signature key sig pk : List UInt8} {address : Word}
  {m : Memory} {empty : Bool}

/-- The actual second CALL carries the locking object and full
flag word, retaining the active stack and the selected backup. -/
theorem Joined.call
    (h : Joined flags signature key ptr address (flagMemory m empty sig pk) t u)
    (small : pk.length ≤ 10000) :
    ∃ s, CheckedTrace permissions u s ∧
      EvalCall coreAMD64VerifyScriptBase sp 0x6000 (flagRegisters flags)
        523 (flagRegisters flags 6) 2304 s ∧
      Retained flags signature key ptr address (flagMemory m empty sig pk) s := by
  let supplied : Core.CallerMemory (BitVec 64) := ⟨Core.SequenceWitness.install m empty⟩
  have ctx := Split.context (sig := sig) small
  have code : Mapped coreAMD64VerifyScriptBase part u.mem :=
    h.frame.2 ctx.text ctx.exec (held (by decide +kernel))
  obtain ⟨tls, _, saved, args, selected, main, reads⟩ := h.args
  have phase := secondWithHeaders (r := flagRegisters flags) (fs := 0x6000) (f := u.flags)
    code ctx.safe ctx.read ctx.write h.regs args main h.main.header h.backup ctx.target ctx.exec
  rw [← h.pc, ← tls] at phase
  obtain ⟨_, s, run, call, writes, witness, bit, link, head, copy, inputs⟩ := phase
  rw [tls] at call
  have path : CheckedTrace permissions u s := run
  have caller : Span live sp 2568 := held (by decide)
  have same : ∀ a k, Protected live low sp (registers 9) a k →
      readLE s.mem a k = readLE (flagMemory m empty sig pk) a k :=
    fun _ _ safe => (writes _ _ (stackPrefix safe.2.2.1 (by decide))).trans (reads _ _ safe)
  exact ⟨s, path, call,
    ⟨call.2.1, call.2.2.2.2.1, saved.after writes, inputs, witness.trans selected, link, same⟩,
    h.main.after head (fun _ _ gap => writes _ _ (gap _ _ caller)),
    ⟨same, fun image ex span => Eval.preserve path (h.frame.2 image ex span) ex⟩,
    h.supply.path path, by rw [bit]; exact h.bit, copy,
    fun enabled => (h.stored enabled).after caller writes⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
