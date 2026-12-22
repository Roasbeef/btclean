import BtcLean.Impl.ISA.X86.VerifyUnlockFlagBackupPopMatch
import BtcLean.Impl.ISA.X86.VerifyUnlockSigLoop

/-!
  # The flagged locking call advances to its final byte

  The depth test leaves the original script registers and frame
  live. The final cursor lies one byte below the saved end.

  Checked claims:
  * The main vector, reader, status pointer and version are unchanged.
  * A match advances to +490 with the single OP_CHECKSIG byte unread.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.Tokenizer (word)
open VerifyWitness (sp)

open Core.StackItems (Items)

set_option maxRecDepth 65536

variable {s t u v : State} {ptr : Word}

open BtcLean.Impl.ISA.EvalImages

variable {flags : Script.Flags} {hash signature key : List UInt8} {address array : Word}
  {entry next : State} {items : Items}

variable {checked : State}

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The comparison charge and the Boolean preparation, test and
removal preserve the control words for the next token. -/
theorem Matched.fields
    (pass : Matched flags signature key array ptr address s v u checked)
    (handler : EqualAt hash array items next entry v) : SigFields checked.mem := by
  have start := handler.read.frame
  have same (off : Word) (k : Nat) (fit : off.toNat + k ≤ 1856)
      (gap : DisjointRead (sp + 100#64) 4 (sp + off) k) :
      readLE checked.mem (sp + off) k = readLE entry.mem (sp + off) k := by
    rw [pass.reads.2 _ _ fit, handler.mem, Eval.charge, gap.read_store]
  constructor
  all_goals simp (disch := first | decide | exact separate (by decide) (by decide) (by decide))
    only [Eval.References, same]
  exacts [start.refs, start.last, handler.read.active, start.version, start.main, start.status,
    start.alt]

/-- The comparison ends before the last locking-script opcode, so the
actual interpreter loop proceeds to +490 and increments the position. -/
theorem Matched.advance (h : Matched flags signature key array ptr address s v u checked)
    (handler : EqualAt hash array items next entry v) (size : hash.length = 20) :
    ∃ t, SigLoop hash array [(ptr, signature), (address, key)] checked t := by
  obtain ⟨source, image, _, _⟩ := handler.loaded size h.reads
  have fields := h.fields handler
  have code := region_mapped image 0 2048
  have ex : UserSpan permissions.executable coreAMD64EvalScriptBase coreAMD64EvalScript.size :=
    executable (by decide) (by decide +kernel)
  have run := region_span ex (by decide +kernel : 0 + 2048 ≤ coreAMD64EvalScript.size)
  rw [BitVec.add_zero, ← Eval.body_eq] at code run
  have path := Eval.advance (f := checked.flags) (fs := checked.fsBase) code h.regs.2.1
    (readable (by decide)) (writable (by decide) (by decide)) (by decide) run
  rw [← h.pc] at path
  obtain ⟨_, t, trace, pc, mem, tls, liveRegs⟩ := path
  rw [h.iter, fields.last, ite_eq_left (by decide)] at pc
  have keep : SigReads checked.mem t.mem := by rw [mem]; exact .increment _
  refine ⟨t, trace, pc, mem, tls.trans h.tls, ⟨(liveRegs 4 (by decide)).trans h.regs.1,
    (liveRegs 5 (by decide)).trans h.regs.2.1, (liveRegs 12 (by decide)).trans h.regs.2.2⟩,
    Eval.preserve trace image ex, keep.source source, fields.after keep, ?_, ?_, ?_, ?_, ?_,
    h.space⟩
  all_goals rw [mem]
  · simp (disch := decide) only [Eval.increment, DisjointRead.read_field, h.count]
  · simp (disch := decide) only [Eval.increment, DisjointRead.read_field, h.iter]
  · have gap : DisjointRead (sp + 108#64) 4 (data + 24) 1 :=
      separate (by decide) (by decide) (by decide)
    apply h.rest.after
    intro i hi
    have eq := (gap.field i 1 hi).read_store checked.mem (readLE checked.mem (sp + 108#64) 4 + 1)
    rw [Btcd.RiscV.readByte, Btcd.RiscV.readByte] at eq
    simpa [Eval.increment, word, BitVec.zeroExtend, BitVec.truncate] using
      congrArg (BitVec.truncate 8) eq
  · have gap : DisjointRead (sp + 108#64) 4 (sp + 288#64) 24 :=
      separate (by decide) (by decide) (by decide)
    exact h.readerAt.after fun i hi => (gap.field i 8 hi).read_store _ _
  have gap : DisjointRead (sp + 108#64) 4 (sp + 1984#64) 24 :=
    separate (by decide) (by decide) (by decide)
  exact h.stack.after (h.stack.header.after fun i hi => (gap.field i 8 hi).read_store _ _)
    (fun _ _ outside => (outside _ _ (held (by decide))).read_store _ _)

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
