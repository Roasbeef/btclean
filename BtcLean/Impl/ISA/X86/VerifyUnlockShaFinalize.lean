import BtcLean.Impl.ISA.X86.VerifyUnlockShaWritten
import BtcLean.Impl.ISA.X86.EvalHashFinalizeCall

/-!
  # The x86-64 P2PKH caller at SHA-256 Finalize

  The handler keeps both its zeroed result vector and the receiver
  across Write. It checks the vector before supplying a separate
  32-byte destination for SHA-256.

  Checked claims:
  * The real length check and CALL reach the pinned Finalize method.
  * The incoming receiver holds the state for the selected key.
  * The receiver, destination and stack scratch are separate.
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

open Eval.Hash (finishCode_eq invokeFinalize)

variable {fin : State}

/-- The checked caller invokes Finalize with Write's actual receiver,
a distinct intermediate output and room for the service's scratch. -/
structure Finalizing (key : List UInt8) (call out fin : State) : Prop where
  /-- The linked length check and CALL consume the Write return. -/
  path : CheckedTrace permissions out fin
  /-- The PC addresses Finalize. -/
  pc : fin.pc = coreAMD64Sha256FinalizeBase
  /-- The callee has the pinned symbol bytes at this address. -/
  code : Mapped fin.pc coreAMD64Sha256Finalize fin.mem
  /-- The whole method is executable. -/
  exec : UserSpan permissions.executable fin.pc coreAMD64Sha256Finalize.size
  /-- The stack permits a return to EvalScript+9616. -/
  entry : LibraryEntry fin (coreAMD64EvalScriptBase + 9616)
  /-- The callee receives the buffered SHA state. -/
  receiver : fin.regs 7 = sp + 1488#64
  /-- The destination points to the intermediate digest on the stack. -/
  dest : fin.regs 6 = sp + 1712#64
  /-- The final 20-byte result and intermediate buffer pointers are saved. -/
  saved : fin.regs 13 = reader 20 ∧ fin.regs 14 = fin.regs 6
  /-- The caller's register frame and script survive. -/
  regs : fin.fsBase = 0x6000 ∧ fin.regs 5 = sp + 1840 ∧ fin.regs 12 = call.regs 12
  /-- The entire receiver is readable and writable. -/
  access : UserSpan permissions.readable (fin.regs 7) 104 ∧
    UserSpan permissions.writable (fin.regs 7) 104
  /-- The destination is writable. -/
  write : UserSpan permissions.writable (fin.regs 6) 32
  /-- The receiver and destination are disjoint. -/
  gap : DisjointRead (fin.regs 7) 104 (fin.regs 6) 32
  /-- Neither object overlaps the stack scratch or link. -/
  below : DisjointRead (scratchAt (fin.regs 4)) 4104 (fin.regs 7) 104 ∧
    DisjointRead (scratchAt (fin.regs 4)) 4104 (fin.regs 6) 32
  /-- The receiver still holds the exact message state. -/
  data : Core.Sha.Buffered fin.mem (fin.regs 7) key
  /-- All other reads survive the Write reply and checked CALL. -/
  effects : ShaEffects call.mem fin.mem

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The handler observes the actual vector length 20 before calling
Finalize with the receiver and intermediate buffer. -/
theorem Writing.finalizing
    (h : Writing sig hash signature key array ptr address fresh last ctor back call)
    (returned : AfterWrite key scratch call out) :
    ∃ fin, Finalizing key call out fin := by
  have ex : UserSpan permissions.executable coreAMD64EvalScriptBase coreAMD64EvalScript.size :=
    executable (by decide) (by decide +kernel)
  have image := returned.effects.keeps.mapped
    (ex.mono fun _ h => permissions.protectedCode _ h.2) h.code
  have code := region_mapped image 9574 42
  have exec := region_span ex (by decide +kernel : 9574 + 42 ≤ coreAMD64EvalScript.size)
  rw [← finishCode_eq] at code exec
  have run := invokeFinalize (r := out.regs) (f := out.flags) (fs := out.fsBase)
    code exec returned.top returned.bp returned.saved (readable (by decide))
    (returned.effects.result h.result) (writable (by decide) (by decide)) (by decide)
  rw [← show out.pc = coreAMD64EvalScriptBase + 9574#64 + 0 from returned.pc] at run
  obtain ⟨_, fin, path, target, tls, top, obj, dest, _, bp, script, buf, mid, df, mem⟩ := run
  have pc : fin.pc = coreAMD64Sha256FinalizeBase := target
  have effects : ShaEffects call.mem fin.mem := by rw [mem]; exact returned.effects.push _
  have clear : fin.directionFlag = false := by
    unfold State.directionFlag dfSlot
    rw [df]
    exact returned.regs.2.2
  have slot : readLE fin.mem (sp - 8) 8 = coreAMD64EvalScriptBase + 9616 := by
    rw [mem]
    exact Scan.read_eight ..
  refine ⟨fin, path, pc, ?_, ?_, libraryEntry top clear slot (by decide), obj, dest,
    ⟨buf, mid.trans dest.symm⟩, ⟨tls.trans returned.regs.1, bp.trans returned.bp,
      script.trans returned.regs.2.1⟩, ?_, ?_, ?_, ?_, ?_, effects⟩
  · rw [pc]
    exact (effects.images h.text).shaFinish
  · rw [pc]
    exact executable (by decide) (by decide +kernel)
  · rw [obj]
    exact ⟨readable (by decide), writable (by decide) (by decide)⟩
  · rw [dest]
    exact writable (by decide) (by decide)
  · rw [obj, dest]
    exact separate (by decide) (by decide) (by decide)
  · rw [top, obj, dest]
    constructor <;> exact separate (by decide) (by decide) (by decide)
  rw [obj, mem]
  exact returned.data.after (base := sp - 8) (n := 8)
    (fun _ _ gap => gap.read_store _ _) (separate (by decide) (by decide) (by decide))

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
