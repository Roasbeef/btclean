import BtcLean.Impl.ISA.X86.VerifyUnlockRipemdWritten

/-!
  # The x86-64 RIPEMD-160 Finalize call

  The receiver now comes from RAX. The destination is the existing
  heap slot whose size the handler checked after SHA-256 Write.

  Checked claims:
  * The reached receiver retains all 32 bytes buffered by Write.
  * The checked CALL supplies a disjoint writable output and return link.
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

open Eval.Hash (invokeRipemdFinish ripemdFinishCode_eq)

/-- The RIPEMD finalizer receives precisely the receiver returned
from Write and the twenty-byte destination from the vector header. -/
structure RipemdFinishing (key : List UInt8) (ripemd out fin : State) : Prop where
  /-- The checked call starts at the return from Write. -/
  path : CheckedTrace permissions out fin
  /-- The target is the pinned Finalize symbol. -/
  pc : fin.pc = coreAMD64Ripemd160FinalizeBase
  /-- The code is present and executable. -/
  code : Mapped fin.pc coreAMD64Ripemd160Finalize fin.mem ∧
    UserSpan permissions.executable fin.pc coreAMD64Ripemd160Finalize.size
  /-- The stack, scratch and link meet the service contract. -/
  entry : LibraryEntry fin (coreAMD64EvalScriptBase + 9658)
  /-- RDI comes from the response register. -/
  receiver : fin.regs 7 = out.regs 0 ∧ fin.regs 7 = sp + 1280#64
  /-- The caller passes the result allocation in RSI. -/
  dest : fin.regs 6 = reader 20
  /-- The caller still has its script and saved digest pointers. -/
  saved : fin.fsBase = 0x6000 ∧ fin.regs 5 = sp + 1840 ∧
    fin.regs 12 = ripemd.regs 12 ∧ fin.regs 13 = fin.regs 6 ∧ fin.regs 14 = sp + 1712#64
  /-- The receiver is readable and writable. -/
  access : UserSpan permissions.readable (fin.regs 7) 96 ∧
    UserSpan permissions.writable (fin.regs 7) 96
  /-- The final output is writable and disjoint from the receiver. -/
  output : UserSpan permissions.writable (fin.regs 6) 20 ∧
    DisjointRead (fin.regs 7) 96 (fin.regs 6) 20
  /-- Neither range overlaps the stack scratch or link. -/
  below : DisjointRead (scratchAt (fin.regs 4)) 4104 (fin.regs 7) 96 ∧
    DisjointRead (scratchAt (fin.regs 4)) 4104 (fin.regs 6) 20
  /-- The receiver contains the exact input delivered to Write. -/
  data : Core.Ripemd.Buffered fin.mem (fin.regs 7) (Sha256.sha256 key)
  /-- The caller retains all bytes outside the working areas. -/
  effects : RipemdEffects ripemd.mem fin.mem

/-- The checked method call consumes Write's actual return value and
the destination retained by R13. -/
theorem RipemdWritten.finalizing (h : RipemdWritten key scratch ripemd call out)
    (prior : RipemdWriting key ripemd back call)
    (live : RipemdLive hash signature key array ptr address fresh ripemd.mem) :
    ∃ fin, RipemdFinishing key ripemd out fin := by
  have ex : UserSpan permissions.executable coreAMD64EvalScriptBase coreAMD64EvalScript.size :=
    executable (by decide) (by decide +kernel)
  have fx := h.effects prior.effects
  have code := region_mapped (fx.image live.code) 9647 11
  have exec := region_span ex (by decide +kernel : 9647 + 11 ≤ coreAMD64EvalScript.size)
  rw [← ripemdFinishCode_eq] at code exec
  have run := invokeRipemdFinish (r := out.regs) (f := out.flags) (fs := out.fsBase)
    code exec h.top.1 (writable (by decide) (by decide)) (by decide)
  rw [← show out.pc = coreAMD64EvalScriptBase + 9647#64 + 0 from h.pc] at run
  obtain ⟨_, f, path, target, tls, top, obj, dst, bp, script, buf, mid, df, mem⟩ := run
  have pc : f.pc = coreAMD64Ripemd160FinalizeBase := target
  have effects : RipemdEffects ripemd.mem f.mem := by rw [mem]; exact fx.push _
  have clear : f.directionFlag = false := by
    unfold State.directionFlag dfSlot
    rw [df]
    exact h.top.2
  have slot : readLE f.mem (sp - 8) 8 = coreAMD64EvalScriptBase + 9658 := by
    rw [mem]
    exact Scan.read_eight ..
  obtain ⟨fs, saved, idx, dest, src⟩ := h.saved
  refine ⟨f, path, pc, ?_, libraryEntry top clear slot (by decide),
    ⟨obj, obj.trans h.receiver.2⟩, dst.trans dest,
    ⟨tls.trans fs, bp.trans saved, script.trans idx, buf.trans dst.symm,
      mid.trans src⟩, ?_, ?_, ?_, ?_, effects⟩
  · rw [pc]
    exact ⟨(effects.images live.text).ripemdFinish, executable (by decide) (by decide +kernel)⟩
  · rw [obj, h.receiver.2]
    exact ⟨readable (by decide), writable (by decide) (by decide)⟩
  · rw [obj, h.receiver.2, dst, dest]
    exact ⟨digestWritable, separate (by decide) (by decide) (by decide)⟩
  · rw [top, obj, h.receiver.2, dst, dest]
    constructor <;> exact separate (by decide) (by decide) (by decide)
  rw [obj, mem]
  apply h.data.after (base := sp - 8) (n := 8) (fun _ _ gap => gap.read_store _ _)
  rw [h.receiver.2]
  exact separate (by decide) (by decide) (by decide)

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
