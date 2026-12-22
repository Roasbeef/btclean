import BtcLean.Impl.ISA.X86.VerifyNullPostEval
import BtcLean.Impl.ISA.X86.VerifyTruth

/-!
  # Testing the single x86-64 result of OP_0 and CHECKSIG

  The locking interpreter returned success. Its only vector has
  null begin and end pointers, so the top scan takes the false
  branch without reading a payload.

  Checked claims:
  * The linked verifier enters the false branch at +592.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {flags : Script.Flags} {hash key : List UInt8} {origin done t main : State}
  [supplied : Core.CallerMemory (BitVec 64)]

/-- The linked truth scan sees the actual empty vector and reaches
the false branch with the original memory and caller arguments. -/
theorem NullFalseResult.test (h : NullFalseResult flags hash key origin done t)
    (size : hash.length = 20) :
    CheckedArrives permissions t
      (TopChoice coreAMD64VerifyScriptBase sp 0x6000 (registers 9)
        (Core.SequencePool.headers 4) (Core.SequencePool.headers 4 + 24) t.mem false) := by
  let array := Core.SequencePool.headers 4
  have small := (Spend.keyHashLength size).le.trans (by decide : 25 ≤ 10000)
  have image := h.source.loaded (verifier small) (executable (by decide) (by decide +kernel))
    (held (by decide +kernel)) (by decide)
  have code := region_mapped image 0 960
  rw [BitVec.add_zero, ← truthCode_eq] at code
  have ex : UserSpan permissions.executable coreAMD64VerifyScriptBase truthCode.size :=
    executable (by decide) (by decide +kernel)
  obtain ⟨_, _, top, bp, status, _⟩ := h.caller.caller.1
  obtain ⟨rsp, _, rbp, _, _, _, errReg⟩ := h.restored
  rw [top, BitVec.add_assoc] at rsp
  have eq : (⟨coreAMD64VerifyScriptBase + 523, t.regs, t.flags, t.mem, 0x6000⟩ : State) = t :=
    by rw [← h.pc, ← h.tls]
  have last := h.head.2.1
  rw [BitVec.add_assoc] at last
  have view : Core.ScriptRange t.mem 0 0 [] := ⟨by decide, by decide, by simp⟩
  have read : UserSpan permissions.readable 0 0 := ⟨by decide, fun i hi => by omega⟩
  have element : UserSpan permissions.readable array 96 := h.slots.1.2.1
  rw [← eq]
  have pos : Core.SequencePool.headers 4 + 24 + -24 = Core.SequencePool.headers 4 := by decide
  have endAt : Core.SequencePool.headers 4 + 24 + -16 = Core.SequencePool.headers 4 + 8 :=
    by decide
  refine topItem code (readable (by decide)) (writable (by decide) (by decide))
    rsp (rbp.trans bp) (errReg.trans status) h.yes h.head.1 last (by decide)
    ?_ ?_ (by rw [pos]; exact h.item.1) (by rw [endAt]; exact h.item.2.1) view read ex
  · rw [pos]
    simpa using element.field 0 8 (by decide)
  rw [endAt]
  exact element.field 8 8 (by decide)

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
