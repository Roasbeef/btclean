import BtcLean.Impl.ISA.X86.VerifyUnlockRipemdReturn
import BtcLean.Impl.ISA.X86.EvalRipemdCalls

/-!
  # The linked x86-64 RIPEMD-160 Write call

  The same register values from the constructor select the initialized
  receiver and the result of SHA-256 Finalize.

  Checked claims:
  * The next method sees the exact digest and its full length.
  * The stack link, scratch, receiver and message occupy separate ranges.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Core.SplitScript (src)
open Core.SequencePool (headers Earlier)
open Core.StackItems (withItems Items)
open VerifyWitness (sp low)

set_option maxRecDepth 65536

variable {sig pk hash tail signature key : List UInt8} {tokens : List Script.Token}
  {m : Memory} {items : Items} {old stop ptr address : Word} {count : Nat} {v : State}

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Span)
open Core.SequencePool (reader)
open Scan (Framed)

variable {array fresh : Word} {last ctor back call out done : State} {heap scratch : Memory}

variable {ripemd fin wrote result : State}

open Eval.Hash (invokeRipemdWrite ripemdWriteCode_eq)

/-- The Write method receives a fresh receiver, the previous digest
as input and constant length 32. -/
structure RipemdWriting (key : List UInt8) (ripemd back call : State) : Prop where
  /-- The first method starts from the constructor's actual return. -/
  path : CheckedTrace permissions back call
  /-- The target is the pinned Write symbol. -/
  pc : call.pc = coreAMD64Ripemd160WriteBase
  /-- The symbol's code is present and executable. -/
  code : Mapped call.pc coreAMD64Ripemd160Write call.mem ∧
    UserSpan permissions.executable call.pc coreAMD64Ripemd160Write.size
  /-- The call supplies its stack frame and link. -/
  entry : LibraryEntry call (coreAMD64EvalScriptBase + 9647)
  /-- RDI names the constructor's object. -/
  receiver : call.regs 7 = sp + 1280#64
  /-- RSI names the SHA output, with its full length in RDX. -/
  src : call.regs 6 = sp + 1712#64 ∧ call.regs 2 = 32
  /-- The original thread, frame, script and digest registers survive. -/
  saved : call.fsBase = 0x6000 ∧ call.regs 5 = sp + 1840 ∧
    call.regs 12 = ripemd.regs 12 ∧ call.regs 13 = reader 20 ∧ call.regs 14 = call.regs 6
  /-- The receiver is readable and writable. -/
  access : UserSpan permissions.readable (call.regs 7) 96 ∧
    UserSpan permissions.writable (call.regs 7) 96
  /-- All input bytes are readable and disjoint from the receiver. -/
  input : UserSpan permissions.readable (call.regs 6) 32 ∧
    DisjointRead (call.regs 7) 96 (call.regs 6) 32
  /-- Neither object overlaps stack scratch or link. -/
  below : DisjointRead (scratchAt (call.regs 4)) 4104 (call.regs 7) 96 ∧
    DisjointRead (scratchAt (call.regs 4)) 4104 (call.regs 6) 32
  /-- The receiver has the common initial state. -/
  init : Core.Ripemd.Initial call.mem (call.regs 7)
  /-- The input is the previous digest of this exact key. -/
  digest : DigestAt call.mem (call.regs 6) key
  /-- The constructor and caller only affect the expected frame. -/
  effects : RipemdEffects ripemd.mem call.mem

/-- The instructions following the constructor RET establish all
preconditions of the single-block RIPEMD Write service. -/
theorem RipemdReady.write (h : RipemdReady key ripemd back)
    (live : RipemdLive hash signature key array ptr address fresh ripemd.mem) :
    ∃ call, RipemdWriting key ripemd back call := by
  have ex : UserSpan permissions.executable coreAMD64EvalScriptBase coreAMD64EvalScript.size :=
    executable (by decide) (by decide +kernel)
  have code := region_mapped (h.effects.image live.code) 9631 16
  have exec := region_span ex (by decide +kernel : 9631 + 16 ≤ coreAMD64EvalScript.size)
  rw [← ripemdWriteCode_eq] at code exec
  have run := invokeRipemdWrite (r := back.regs) (f := back.flags) (fs := back.fsBase)
    code exec h.regs.1 (writable (by decide) (by decide)) (by decide)
  rw [← show back.pc = coreAMD64EvalScriptBase + 9631#64 + 0 from h.pc] at run
  obtain ⟨_, c, path, target, tls, top, obj, src, len, bp, script, buf, mid, df, mem⟩ := run
  have pc : c.pc = coreAMD64Ripemd160WriteBase := target
  have effects : RipemdEffects ripemd.mem c.mem := by rw [mem]; exact h.effects.push _
  have clear : c.directionFlag = false := by
    unfold State.directionFlag dfSlot
    rw [df]
    exact h.saved.2
  have slot : readLE c.mem (sp - 8) 8 = coreAMD64EvalScriptBase + 9647 := by
    rw [mem]
    exact Scan.read_eight ..
  have frame : Framed back.mem c.mem (sp - 8) 8 := by
    rw [mem]
    exact fun _ _ gap => gap.read_store _ _
  refine ⟨c, path, pc, ?_, libraryEntry top clear slot (by decide), obj.trans h.receiver,
    ⟨src.trans h.buffers.2, len⟩, ⟨tls.trans h.regs.2.2, bp.trans h.regs.2.1,
      script.trans h.saved.1, buf.trans h.buffers.1, mid.trans src.symm⟩, ?_, ?_, ?_,
    ?_, ?_, effects⟩
  · rw [pc]
    exact ⟨(effects.images live.text).ripemdWrite, executable (by decide) (by decide +kernel)⟩
  · rw [obj, h.receiver]
    exact ⟨readable (by decide), writable (by decide) (by decide)⟩
  · rw [obj, src, h.receiver, h.buffers.2]
    exact ⟨readable (by decide), separate (by decide) (by decide) (by decide)⟩
  · rw [top, obj, src, h.receiver, h.buffers.2]
    constructor <;> exact separate (by decide) (by decide) (by decide)
  · rw [obj]
    apply h.init.after frame
    rw [h.receiver]
    exact separate (by decide) (by decide) (by decide)
  rw [src]
  apply h.digest.after frame
  rw [h.buffers.2]
  exact separate (by decide) (by decide) (by decide)

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
