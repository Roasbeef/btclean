import BtcLean.Impl.ISA.X86.VerifySavedPairRelease

/-!
  # Preserving both main bounds during saved-stack cleanup

  An encoding error leaves two active slots. The equality error
  leaves three. The delete and its reply preserve both bounds
  for either depth and retain the Boolean chosen by the verifier.

  Checked claims:
  * The actual delete returns to the pushed link.
  * The original guard, registers and caller frame survive.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Scan (Framed)
open VerifyWitness (sp resume resume_abi)

set_option maxRecDepth 65536

variable {flags : Script.Flags} {array : Word} {s t u : State}

variable {bound : Word} {yes : Bool}

/-- Both active bounds and the selected result remain in saved
registers throughout the release of the P2SH copy. -/
structure ReleaseFrame (flags : Script.Flags) (array bound : Word) (yes : Bool)
    (s : State) : Prop where
  /-- Code, guard, original registers and incoming link are still present. -/
  env : Cleanup permissions live coreAMD64VerifyScriptBase sp 0x6000
    0xc0ffee 0x5000 (flagRegisters flags) s.mem
  /-- The verifier is still in its original thread. -/
  tls : s.fsBase = 0x6000
  /-- Both main bounds and the result are loaded for destruction. -/
  bounds : Leaving sp array bound yes s.regs

/-- A checked sized delete resumes at the actual link with both
main bounds, the saved result and the original return frame intact.
The responder leaves memory unchanged after the caller's spills. -/
theorem ReleaseFrame.release {link ptr width : Word}
    (h : ReleaseFrame flags array bound yes s)
    (edge : CheckedTrace permissions s t)
    (args : DeleteAt coreAMD64VerifyScriptBase sp s.fsBase link ptr width s.mem t)
    (nz : ptr ≠ 0)
    (bp : t.regs 5 = sp + 2624) (first : t.regs 13 = array)
    (last : t.regs 3 = bound) (no : t.regs 12 = Verify.answer yes) :
    ViaDelete permissions live respond coreAMD64VerifyScriptBase sp link ptr width
      s (resume t 0) ∧
    (resume t 0).pc = coreAMD64VerifyScriptBase + link ∧
    ReleaseFrame flags array bound yes (resume t 0) ∧ Framed s.mem (resume t 0).mem sp 1968 := by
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
