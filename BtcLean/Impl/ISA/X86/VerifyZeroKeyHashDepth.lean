import BtcLean.Impl.ISA.X86.VerifyZeroKeyHashInstalled
import BtcLean.Impl.ISA.X86.VerifyUnlockHashDepth

/-!
  # OP_HASH160 publication with an empty key, depth

  The second occupied slot holds a null vector throughout this
  operation.

  Checked claims:
  * The depth check reaches the literal with the original caller intact.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory storeLE readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.Core
open VerifyWitness (sp low)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open Core.SequencePool (reader)
open StackItems (Items)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.TokenizerImages
open StackItems (withItems withRegion Contents Backed restrictFresh)

variable {second : Bool} {b c s t u v : State} {ptr : Word} {n : Nat}
  {flags : Script.Flags} {signature sig pk hash : List UInt8} {token : Script.Token}
  {address : Word} {m out heap : Memory} {empty : Bool}

open StackItems

variable {array fresh pos : Word}
  {call result returned request alloc stub copied released after ended : State}
  {r : Nat → Word}

/-- The jump at +3093 and linked comparison see three main entries
and zero alternate entries. Execution may advance the opcode position. -/
theorem depthZeroKey
    (h : Released signature [] (signatureSlot signature) 0 array fresh copied released after)
    (ready : ZeroKeyPrepared hash signature array call copied) :
    ∃ ended, DepthChecked after ended := by
  obtain ⟨r, _, before⟩ := ready.control
  obtain ⟨head, _, exit, _, _, _, arg, _⟩ :=
    before.after (retainedZeroKey h ready.stack) h.image
  have image := region_mapped h.image 3032 66
  have ex := region_span exit.exec (by decide +kernel : 3032 + 66 ≤ coreAMD64EvalScript.size)
  rw [← Eval.Hash.stackCode_eq] at image ex
  have resume := Eval.Hash.resume (r := after.regs) (f := after.flags) (fs := after.fsBase)
    image ex (by decide)
  rw [← show after.pc = coreAMD64EvalScriptBase + 3032#64 + 61 from h.link] at resume
  obtain ⟨_, s, path, pc, tls, regs, mem⟩ := resume
  have code := region_mapped h.image 0 2048
  have exec := region_span exit.exec (by decide +kernel : 0 + 2048 ≤ coreAMD64EvalScript.size)
  rw [BitVec.add_zero, ← Eval.body_eq] at code exec
  have both := releaseZeroKeyHeader h ready.stack
  have limit := Eval.limit (n := 3) (k := 0) (fs := s.fsBase) (f := s.flags)
    code h.regs.1.2.1 exit.access (readable (by decide)) (arg.trans head)
    both.1 both.2.1 exit.alt exit.last (by decide) (by decide)
    (exit.exec.2 8016 (by decide +kernel)).1 exec
  rw [← show s.pc = coreAMD64EvalScriptBase + 638 from pc, ← regs, ← mem] at limit
  obtain ⟨_, t, test, next, same, segment, reg⟩ := limit
  rw [ite_eq_right (by decide)] at next
  exact ⟨t, path.trans test, next, same.trans mem, segment.trans (tls.trans h.regs.2),
    (reg 4 (by decide)).trans ((congrFun regs 4).trans h.regs.1.1),
    (reg 5 (by decide)).trans ((congrFun regs 5).trans h.regs.1.2.1),
    (reg 12 (by decide)).trans (congrFun regs 12)⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
