import BtcLean.Impl.ISA.X86.VerifyUnlockSigReach
import BtcLean.Impl.ISA.X86.EvalCheckSigBuilderWrites

/-!
  # The verified x86-64 signature script path

  The helper reserves 184 bytes below the call link. The selected
  version and four actual stack arguments determine the legacy branch.
  No checker service is consulted in this prefix.

  Checked claims:
  * The full scriptCode source reaches the 25-byte inline copy.
  * The same execution enters the signature builder at the loaded PC.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Core.StackItems (Items withRegion withItems prior)
open Core.SequencePool (reader payload headers)
open StackCopy (DataAllocation)
open BtcLean.Impl.ISA.TokenizerImages
open VerifyWitness (sp low)

set_option maxRecDepth 65536

variable {sig pk hash tail signature key : List UInt8} {tokens : List Script.Token}
  {m : Memory} {items : Items} {old stop ptr address : Word} {count : Nat} {v : State}

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Span)
variable {array fresh : Word} {last ctor back call done ripemd fin result ended : State}
  {scratch heap : Memory} {r : Nat → Word} {a : Word} {n : Nat}

variable {checked next start entry w u out req alloc : State} {yes : Bool}

open Eval.Payload.Sequence (occupied)
open BtcLean.Impl.Btcd.RiscV (storeLE)
variable {t point sent target before : State}

open Eval.CheckSig

/-- The frame base after the handler's 40-byte call area and the
helper's 184 bytes of local storage and saved registers. -/
def helperSP : Word := sp - 224

/-- The checked path enters the base script branch with concrete
memory and arguments, then copies the program and calls the builder. -/
structure BuilderPath (s t : State) : Prop where
  /-- This is the same checked run to the point where copying begins. -/
  via : ∃ b, CheckedTrace permissions s b ∧
    b.mem = localScript s.mem helperSP 0x4800 (readLE s.mem (0x6000 + 40) 8) s.regs ∧
    CheckedTrace permissions b t ∧ BuilderAt helperSP data b t
  /-- The signature builder keeps the thread base. -/
  tls : t.fsBase = 0x6000
  /-- RDI receives the empty CScript and RSI the original signature. -/
  args : t.regs 7 = helperSP + 80 ∧ t.regs 6 = s.regs 7
  /-- The six saved values at the builder preserve both vectors,
  zero flags, status and result pointers, and the zero base version. -/
  regs : t.regs 5 = s.regs 7 ∧ t.regs 12 = s.regs 6 ∧ t.regs 13 = 0 ∧
    t.regs 14 = registers 9 ∧ t.regs 15 = sp + 178 ∧ t.regs 3 = 0

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The original call supplies the arguments, script extent, writable
frame and guard needed by the checked base-version builder path. -/
theorem BoundSigCall.build {s : State}
    (h : BoundSigCall hash signature key array ptr address v u entry s) :
    ∃ t, BuilderPath s t := by
  have checker := h.pointer
  have version := h.version
  have status := h.status
  have result := h.result.1
  rw [h.top] at checker version status result
  have ver : (readLE s.mem (helperSP + 200) 4).truncate 32 = 0 :=
    Eval.Hash.readHalves.1.trans (congrArg (BitVec.truncate 32) version)
  have write : UserSpan permissions.writable helperSP 184 := writable (by decide) (by decide)
  obtain ⟨b, first, pc, fs, mem, rsp, sig, pub, flags, err, out, legacy, dataAt, last, dst⟩ :=
    enterBase (guard := readLE s.mem (0x6000 + 40) 8) h.image h.exec h.pc h.top h.zero
      write (SequencePool.readable (by decide)) checker ver status result (by rw [h.tls])
      (by rw [h.tls]; exact SequencePool.readable (by decide))
      (by rw [h.tls]; exact separate (by decide) (by decide) (by decide))
      (by decide) h.first h.script.2
  have read := h.readable
  rw [h.first] at read
  obtain ⟨t, second, path⟩ :=
    transfer (Eval.preserve first h.image h.exec) h.exec pc rsp legacy dataAt last dst
      read write (writable (by decide) (by decide))
      (separate (by decide) (by decide) (by decide)) (by decide) (by decide)
  obtain ⟨a, b', c, d, e, g⟩ := path.regs
  exact ⟨t, ⟨b, first, mem, second, path⟩, path.tls.trans (fs.trans h.tls),
    ⟨path.args.1, path.args.2.trans sig⟩, a.trans sig, b'.trans pub, c.trans flags,
    d.trans err, e.trans out, g⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
