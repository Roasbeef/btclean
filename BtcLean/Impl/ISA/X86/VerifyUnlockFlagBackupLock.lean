import BtcLean.Impl.ISA.X86.VerifyUnlockFlagBackupCall

/-!
  # The flagged locking script is loaded at EvalScript entry

  The checked CALL reaches the original locking program. Both
  scripts, checker, TLS guard and code share the same installed
  memory as the first invocation.

  Checked claims:
  * The actual interpreter receives the full projected consensus word.
  * The locking program and helper inputs refer to the reached memory.
  * The saved stack and original operands survive the CALL.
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
open Core.SplitScript (src)
open BtcLean.Impl.ISA.EvalImages

variable {flags : Script.Flags} {signature key sig pk : List UInt8} {address : Word}
  {m : Memory} {empty : Bool} {left right : Script.Token}

/-- The flagged locking invocation retains both vector states and
has the full program, reader and allocator inputs at the real entry. -/
structure Lock (flags : Script.Flags) (signature key pk : List UInt8) (ptr address : Word)
    (m : Memory) (s : State) : Prop extends Retained flags signature key ptr address m s where
  /-- The linked caller pushes +523 and names the spent output script. -/
  call : EvalCall (0 + coreAMD64VerifyScriptBase) sp 0x6000 (flagRegisters flags)
    523 (flagRegisters flags 6) 2304 s
  /-- RDX contains the complete consensus flag word in its low 32 bits. -/
  flagsWord : (s.regs 2).truncate 32 = Spend.coreFlagWord flags
  /-- The second interpreter starts from the installed locking script. -/
  program : Eval.Program permissions s.mem (0 + coreAMD64EvalScriptBase) sp 0x6000 (registers 9)
    0xc0ffee (0 + coreAMD64VerifyScriptBase + 523) s.regs data (data + word pk.length) pk
  /-- The verified reader and allocation resources refer to this invocation. -/
  inputs : Eval.Payload.Inputs permissions live s.mem s.regs (0 + coreAMD64EvalScriptBase)
    sp low 0x6000 (registers 9) 0xc0ffee data pk.length

/-- The original script pair and flag word reach the second
interpreter with its current program and helper mappings. -/
theorem locking (m : Memory) (empty : Bool) (flags : Script.Flags)
    (seq : Spend.PushSequence sig [left, right]) (small : pk.length ≤ 10000) :
    ∃ ptr address t u s,
      UnlockedSequence permissions live respond 0 move sp low 0x6000 0xc0ffee src
        (src + word sig.length) (flagRegisters flags) .unknown
        (flagMemory m empty sig pk) sig (Core.SequencePool.headers 2) 2
        [(ptr, left.data), (address, right.data)] t ∧
      FlagStack flags left.data right.data ptr address (flagMemory m empty sig pk) t ∧
      Joined flags left.data right.data ptr address (flagMemory m empty sig pk) t u ∧
      CheckedTrace permissions u s ∧
      Lock flags left.data right.data pk ptr address (flagMemory m empty sig pk) s := by
  let supplied : Core.CallerMemory (BitVec 64) := ⟨Core.SequenceWitness.install m empty⟩
  obtain ⟨ptr, address, t, u, run, first, joined⟩ := flagMemory.join m empty flags seq small
  obtain ⟨s, path, call, state⟩ := joined.call small
  have e := KeyHash.entry seq (seq.pairLength.trans (by decide)) small (by simp)
  have res := flagMemory.resources m empty flags sig small
  have ctx := LockFrame.context (r := flagRegisters flags) state.frame e.ctx res e.guards
  have pk := LockFrame.locking (r := flagRegisters flags) state.frame e.lock
    e.pkObject.1 e.pkObject.2 e.pkBytes.1 e.pkBytes.2.1 e.reader
  have prog := pk.forCall (s := s) ctx .refl (fun _ _ _ => rfl) call (.inr rfl)
    (ctx.exec.2 523 (by decide +kernel)).1
  refine ⟨ptr, address, t, u, s, run, first, joined, path, state, call, ?_, prog, ?_⟩
  · rw [call.2.2.2.2.2.2.2.1]
    change ((Spend.coreFlagWord flags).zeroExtend 64).truncate 32 = _
    simp [BitVec.truncate, BitVec.zeroExtend]
  exact LockFrame.inputs (r := flagRegisters flags) state.frame call e.ctx res e.lock
    e.pkBytes.1 e.pkBytes.2.1 e.pkBytes.2.2 e.reader

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
