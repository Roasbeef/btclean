import BtcLean.Impl.ISA.X86.VerifySavedPairEntry
import BtcLean.Impl.ISA.X86.VerifySavedPairFirst
import BtcLean.Impl.ISA.X86.VerifySavedPairSecond
import BtcLean.Impl.ISA.X86.VerifySavedPairArray
import BtcLean.Impl.ISA.X86.VerifyUnlockFlagBackupVerifyPath

/-!
  # The same verifier frames each saved release

  The caller is still rejecting the locking script. Each request
  names an allocated pointer and its measured size. The existing
  concrete sized-delete service keeps caller memory unchanged.

  Checked claims:
  * Every reached release resumes at the pushed return address.
  * The main bounds, false result, guard and verifier saves survive.
  * All writes stay below the live stack header.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Scan (Framed)
open VerifyWitness (sp resume resume_abi)

set_option maxRecDepth 65536

variable {flags : Script.Flags} {array : Word} {s t u : State}

/-- The active main stack still contains both operands and the null
Boolean. Its bounds and the false result live in saved registers. -/
structure Unwinding (flags : Script.Flags) (array : Word) (s : State) : Prop where
  /-- Code, guard, original registers and incoming link are still present. -/
  env : Cleanup permissions live coreAMD64VerifyScriptBase sp 0x6000
    0xc0ffee 0x5000 (flagRegisters flags) s.mem
  /-- The verifier is still in its original thread. -/
  tls : s.fsBase = 0x6000
  /-- Both main bounds and the result are loaded for destruction. -/
  bounds : Leaving sp array (array + 72) false s.regs

/-- A checked sized delete resumes at the actual link with both
main bounds, the saved result and the original return frame intact.
The responder leaves memory unchanged after the caller's spills. -/
theorem Unwinding.release {link ptr width : Word}
    (h : Unwinding flags array s)
    (edge : CheckedTrace permissions s t)
    (args : DeleteAt coreAMD64VerifyScriptBase sp s.fsBase link ptr width s.mem t)
    (nz : ptr ≠ 0)
    (bp : t.regs 5 = sp + 2624) (first : t.regs 13 = array)
    (last : t.regs 3 = array + 72) (no : t.regs 12 = Verify.answer false) :
    ViaDelete permissions live respond coreAMD64VerifyScriptBase sp link ptr width
      s (resume t 0) ∧
    (resume t 0).pc = coreAMD64VerifyScriptBase + link ∧
    Unwinding flags array (resume t 0) ∧ Framed s.mem (resume t 0).mem sp 1968 := by
  have env := h.env
  rw [← h.tls] at env
  have ask := env.request edge args nz
  have abi := resume_abi live t 0
  obtain ⟨pc, rsp, fs⟩ := ask.resume abi
  have regs := abi.2.2.2.1
  refine ⟨⟨t, ask, deleteAt args.1, abi⟩, pc, ⟨(h.env.after ask abi.2.2.2.2).1,
    fs.trans h.tls, rsp, (regs 5 (by decide)).trans bp, (regs 13 (by decide)).trans first,
    (regs 3 (by decide)).trans last, (regs 12 (by decide)).trans no⟩, ?_⟩
  intro a n gap
  exact args.2.2.2.2.2.2 _ _ (gap.storeField 1864 104 (by decide))

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
