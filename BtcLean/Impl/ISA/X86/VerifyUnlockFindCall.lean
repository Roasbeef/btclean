import BtcLean.Impl.ISA.X86.VerifyUnlockFindInputs

/-!
  # FindAndDelete at the matched helper

    The two objects occupy adjacent regions of the signature helper's
  frame. Check the callee mapping, entry registers and the caller link
  using the exact state returned by the builder.

  Checked claims:
  * EvalChecksig calls the pinned helper with the two local objects.
  * The link is the only store and the saved operands survive.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open VerifyWitness (sp)
open Eval.Deletion
open BtcLean.Impl.Btcd.RiscV (storeLE)
open BtcLean.Impl.ISA.RV64 (Span)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {m : Memory} {ptr address array : Word}
  {v u entry s t z stub back done out : State}

open Eval.InlineInsert

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
variable {y x : State} {n : Nat} {link slot src dst : Word}

open Core.SequencePool (signatureBuffer)
variable {buffer : Word} {last first middle after : State}

/-- The transfer from the builder return to FindAndDelete uses the
original scripts, preserved frame and actual linked target. -/
structure FindCall (last first : State) : Prop where
  /-- The checked transfer starts at the builder return. -/
  trace : CheckedTrace permissions last first
  /-- The PC is the linked helper entry. -/
  pc : first.pc = coreAMD64FindAndDeleteBase
  /-- The installed image covers the complete routine. -/
  code : Mapped coreAMD64FindAndDeleteBase coreAMD64FindAndDelete first.mem
  /-- The only store pushes the actual linked return address. -/
  mem : first.mem = storeLE 8 last.mem (helperSP - 8) (coreAMD64EvalCheckSigBase + 552)
  /-- The stack pointer denotes the link and the guard base is preserved. -/
  frame : first.regs 4 = findSP + 184 ∧ first.fsBase = 0x6000
  /-- RDI addresses the locking script and RSI the returned push object. -/
  args : first.regs 7 = scriptCode ∧ first.regs 6 = pushObject
  /-- All six saved register values still agree with the caller. -/
  held : ∀ i, i ∈ [3, 5, 12, 13, 14, 15] → first.regs i = last.regs i
  /-- The direction flag is clear on entry. -/
  direction : first.directionFlag = false

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- On the actual matched path, EvalChecksig passes the original
locking script and the complete canonical push to FindAndDelete. -/
theorem AtPush.callFind
    (h : AtPush hash signature key ptr address array buffer s t done last)
    (size : hash.length = 20) :
    ∃ first, FindCall last first := by
  obtain ⟨top, tls, df⟩ := h.returned.frame
  have code := h.source.checkSigCode size
  obtain ⟨_, first, steps, pc, fs, mem, rsp, a, b, kept⟩ :=
    Eval.Deletion.callFind (f := last.flags) (fs := last.fsBase) code
      (executable (by decide) (by decide +kernel)) top h.returned.storage.1
      (writable (by decide) (by decide))
  rw [← h.returned.pc] at steps
  change CheckedTrace permissions last first at steps
  exact ⟨first, steps, pc, Eval.preserve steps (h.source.findCode size)
    (executable (by decide) (by decide +kernel)), mem, ⟨rsp, fs.trans tls⟩, ⟨a, b⟩,
    kept, steps.direction.trans df⟩

omit supplied in
/-- The call and six register saves touch no bytes outside the
callee's 184-byte frame and its eight-byte return word. -/
theorem FindCall.savedFrame (h : FindCall last first) :
    Scan.Framed last.mem (Eval.CheckSig.prologue first.mem findSP first.regs) findSP 192 := by
  intro a n gap
  have save : DisjointRead findSP 184 a n := fun i hi => le_trans (by decide) (gap i hi)
  rw [Eval.CheckSig.saveFrame _ _ _ _ _ save, h.mem]
  exact (gap.storeField 184 8 (by decide)).read_store _ _

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
