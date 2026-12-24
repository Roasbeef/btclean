import BtcLean.Impl.ISA.X86.VerifyZeroKeyCall
import BtcLean.Impl.ISA.X86.VerifyUnlockFlagBackupLock

/-!
  # The actual x86-64 locking invocation after a signature and an empty key

  The second interpreter uses the original transaction, flag word and
  witness projection. The empty key survives either backup choice.

  Checked claims:
  * The physical first interpreter return and the second CALL compose.
  * The reached arguments supply the complete locking program and the linked reader.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.Core
open VerifyWitness (sp low)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.TokenizerImages
open StackItems (withItems withRegion Contents Backed restrictFresh)

variable {second : Bool} {b c s t u v : State} {ptr : Word} {n : Nat}
  {flags : Script.Flags} {signature sig pk hash : List UInt8} {token : Script.Token}
  {address : Word} {m out heap : Memory} {empty : Bool}

open BtcLean.Impl.ISA.EvalImages

/-- The flagged locking invocation retains both vector states and
has the full program, reader and allocator inputs at the real entry. -/
structure ZeroKeyLock (flags : Script.Flags) (signature pk : List UInt8)
    (m : Memory) (s : State) : Prop extends ZeroKeyRetained flags signature m s where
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

/-- The checked entry, pushes and backup choice reach the second linked
interpreter with both original scripts and the full consensus word. -/
theorem lockingZeroKey (m : Memory) (empty : Bool) (flags : Script.Flags)
    (seq : ∃ op, Spend.ZeroKeyPush sig token op) (small : pk.length ≤ 10000) :
    ∃ t u s, ZeroKeyUnlocked m empty flags sig pk token t ∧
      ZeroKeyStack flags token.data (flagMemory m empty sig pk) t ∧
      ZeroKeyJoined flags token.data (flagMemory m empty sig pk) t u ∧
      CheckedTrace permissions u s ∧
      ZeroKeyLock flags token.data pk (flagMemory m empty sig pk) s := by
  let supplied : Core.CallerMemory (BitVec 64) := ⟨Core.SequenceWitness.install m empty⟩
  obtain ⟨t, u, run, first, joined⟩ := joinZeroKey m empty flags seq small
  obtain ⟨s, path, call, state⟩ := joined.call small
  have res := flagMemory.resources m empty flags sig small
  have old := Split.context (sig := sig) small
  have ctx := LockFrame.context (r := flagRegisters flags) state.frame old res Split.guards
  have loc : data.toNat = 0x10000 := rfl
  have bytes : Span live data pk.length := held (by omega)
  have gap : DisjointRead low 136 data pk.length :=
    separate (by decide) (by omega) (.inr (by change 0x10000 + _ ≤ 0x27538; omega))
  have reader : Span live (0 + coreAMD64EvalScriptBase + 0xd3b0) coreAMD64GetOp.size :=
    held (by decide +kernel)
  have object : Span live (registers 6) 32 := held (by decide)
  have apart : DisjointRead low 136 (registers 6) 32 :=
    separate (by decide) (by decide) (by decide)
  have lock := Split.locking (sig := sig) small
  have image := LockFrame.locking (r := flagRegisters flags) (bias := 0)
    state.frame lock object apart bytes gap reader
  have prog := image.forCall (s := s) ctx .refl (fun _ _ _ => rfl) call (.inr rfl)
    (ctx.exec.2 523 (by decide +kernel)).1
  refine ⟨t, u, s, run, first, joined, path, state, call, ?_, prog, ?_⟩
  · rw [call.2.2.2.2.2.2.2.1]
    change ((Spend.coreFlagWord flags).zeroExtend 64).truncate 32 = _
    simp [BitVec.truncate, BitVec.zeroExtend]
  exact LockFrame.inputs (r := flagRegisters flags) (bias := 0) state.frame call old res lock
    bytes gap (readable (by omega)) reader

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
