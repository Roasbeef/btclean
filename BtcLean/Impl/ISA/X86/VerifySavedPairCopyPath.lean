import BtcLean.Impl.ISA.X86.VerifySavedPairEnterFlags
import BtcLean.Impl.ISA.X86.VerifyUnlockFlagBackupSigCall
import BtcLean.Impl.ISA.X86.VerifyUnlockSigBuilt

/-!
  # The locking script copy preserves every consensus flag

  The 25-byte payload fits in the helper's inline storage.
  The measured loop copies those bytes before the nested builder
  call. The incoming flag word remains in R13.

  Checked claims:
  * The call reaches the signature builder with its own return link.
  * Both vectors, the status and result pointers and the flags survive.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.TokenizerImages
open VerifyWitness (sp low)
open Core.SequencePool (reader headers)
open Eval.CheckSig

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {array ptr address : Word}
  {s t u v entry z out x y : State} {m heap : Memory}

/-- The checked path enters the base script branch with concrete
memory and arguments, then copies the program and calls the builder. -/
structure CopyPath (s t : State) : Prop where
  /-- This is the same checked run to the point where copying begins. -/
  via : ∃ b, CheckedTrace permissions s b ∧
    b.mem = localScript s.mem helperSP 0x4800 (readLE s.mem (0x6000 + 40) 8) s.regs ∧
    CheckedTrace permissions b t ∧ BuilderAt helperSP data b t
  /-- The signature builder keeps the thread base. -/
  tls : t.fsBase = 0x6000
  /-- RDI receives the empty CScript and RSI the original signature. -/
  args : t.regs 7 = helperSP + 80 ∧ t.regs 6 = s.regs 7
  /-- The six saved values at the builder preserve both vectors,
  the flag word, status and result pointers, and the zero base version. -/
  regs : t.regs 5 = s.regs 7 ∧ t.regs 12 = s.regs 6 ∧ t.regs 13 = s.regs 9 ∧
    t.regs 14 = registers 9 ∧ t.regs 15 = sp + 178 ∧ t.regs 3 = 0

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The original call supplies the arguments, script extent, writable
frame and guard needed by the checked base-version builder path. -/
theorem SigInvocation.copy {flags : Script.Flags}
    (h : SigInvocation flags hash signature key ptr address v u entry s) :
    ∃ t, CopyPath s t := by
  have checker := h.checker
  have version := h.version
  have status := h.status
  have result := h.result.1
  rw [h.top] at checker version status result
  have ver : (readLE s.mem (helperSP + 200) 4).truncate 32 = 0 :=
    Eval.Hash.readHalves.1.trans (congrArg (BitVec.truncate 32) version)
  have write : UserSpan permissions.writable helperSP 184 := writable (by decide) (by decide)
  obtain ⟨b, first, pc, fs, mem, rsp, sig, pub, policy, err, out, legacy, dataAt, last, dst⟩ :=
    enterFlags (guard := readLE s.mem (0x6000 + 40) 8) h.image h.exec h.pc h.top h.mask
      write (SequencePool.readable (by decide)) checker ver status result (by rw [h.tls])
      (by rw [h.tls]; exact SequencePool.readable (by decide))
      (by rw [h.tls]; exact separate (by decide) (by decide) (by decide))
      (by decide) h.script.1 h.script.2
  obtain ⟨t, second, path⟩ :=
    Eval.CheckSig.transfer (Eval.preserve first h.image h.exec) h.exec pc rsp legacy dataAt last dst
      (SequencePool.readable (by decide)) write (writable (by decide) (by decide))
      (separate (by decide) (by decide) (by decide)) (by decide) (by decide)
  obtain ⟨a, b', c, d, e, g⟩ := path.regs
  exact ⟨t, ⟨b, first, mem, second, path⟩, path.tls.trans (fs.trans h.tls),
    ⟨path.args.1, path.args.2.trans sig⟩, a.trans sig, b'.trans pub,
    c.trans (policy.trans h.mask.symm), d.trans err, e.trans out, g⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
