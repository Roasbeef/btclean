import BtcLean.Impl.ISA.RV64.EngineWitnessVerifierRecord
import BtcLean.Impl.ISA.RV64.ExecuteVerifierSpill
import BtcLean.Impl.ISA.RV64.ExecuteVerifierExit

/-!
  # The RV64 verifier constructor after its two local writes

  Checked claims:
  * The constructor saves every parser register and copies all
    fourteen words without disturbing the opcode's stack link.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {i : Nat} {sig h : List UInt8} {signature key : Script.Token}
  {body : TxBody} {input : TxIn} {method : UInt8}
  {m heap : Memory} {a s t u v w out : State}

variable {b c : State}

/-- The verifier constructor starts on this linked body. -/
def ConstructorCode (m : Memory) : Prop :=
  Loaded live old m btcdRV64NewBaseSigVerifierBase btcdRV64NewBaseSigVerifier
    (TextAccess permissions btcdRV64NewBaseSigVerifierBase btcdRV64NewBaseSigVerifier.size)

/-- The local result copy and caller output fit the writable frame
and do not overlap the linked constructor. -/
theorem ConstructorCode.safe (code : ConstructorCode m) :
    DisjointRead verifierSP 584 btcdRV64NewBaseSigVerifierBase btcdRV64NewBaseSigVerifier.size :=
  outside (by decide) (by decide) code.2.2.1 code.2.2.2

/-- The local spill slots begin at +176 and their copy at +64. -/
def verifierLocal (b : State) : Memory :=
  copyVerifier (saveVerifier b.mem verifierSP b.regs) (verifierSP + 176) (verifierSP + 64) 14

/-- Both copies stay strictly below the opcode's own frame. -/
theorem verifierLocal_framed (b : State) :
    Framed b.mem (verifierLocal b) (verifierSP + 64) 224 := by
  intro x n gap
  exact (copyVerifier_framed _ _ _ 14 (by decide) _ _
    (gap.storeField 0 112 (by decide))).trans
    (saveVerifier_framed _ _ _ _ _ (gap.storeField 112 112 (by decide)))

/-- Starting with the actual register return, the constructor reaches
the error test with its two local copies and both error registers. -/
theorem saveLocal (code : ConstructorCode b.mem)
    (pc : b.pc = btcdRV64NewBaseSigVerifierBase + 132) (top : b.regs 2 = verifierSP) :
    CheckedArrives permissions b (fun c =>
      c.pc = btcdRV64NewBaseSigVerifierBase + 282 ∧ c.mem = verifierLocal b ∧
      c.regs 2 = verifierSP ∧ c.regs 27 = b.regs 27 ∧ c.regs 6 = verifierSP + 64 ∧
      c.regs 22 = b.regs 22 ∧ c.regs 23 = b.regs 23) := by
  have write : Span permissions.writable verifierSP 584 := writable (by decide) (by decide)
  obtain ⟨z, path, here, mem, stack, g, dst, src, tag, obj⟩ :=
    verifierSpill (w := false) code.1 code.2.1 code.safe write (by decide) top
  dsimp only [makerBase] at path here
  rw [← pc] at path
  have frame : Framed b.mem z.mem (verifierSP + 176) 112 := by
    rw [mem]
    exact saveVerifier_framed _ _ _
  obtain ⟨c, trace, next, heap, sp, tls, ptr, a, d⟩ :=
    verifierTransfer (w := false) (frame.mapped (code.safe.storeField 176 112 (by decide)) code.1)
      code.2.1 code.safe write (by decide) stack (readable (by decide)) src dst
  dsimp only [makerBase] at trace
  rw [← here] at trace
  rw [mem] at heap
  exact ⟨c, path.trans trace, next, heap, sp, tls.trans g, ptr, a.trans tag, d.trans obj⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
