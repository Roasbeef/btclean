import SailVerifyKeyHashSignature
import BtcLean.Impl.ISA.RV64.VerifyKeyHashPushReach

/-!
  # The extra resolved transfers during RV64 signature checks

  Checked claims:
  * Existing replies at the empty shift, growth, release and copy
    sites retain every byte of the installed executable images.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.SpendImages
open VerifySequencePool (Images permissions respond)
open VerifySequenceFixture (live regs)
open VerifyWitness (fill sp)
open VerifySplitFixture (memory)
open VerifySplitFixture.KeyHash
open CoreSequence (Across PairedPath PairedRun checked paired)

set_option maxRecDepth 65536

open VerifySequencePool (move)
open Core.SequencePool (signatureBuffer)

/-- Zero-count shifts, allocation and release leave guest memory
unchanged. Copies transfer the actual count between two checked
intervals. All use the existing responder at their measured sites. -/
def Service (s t : State) : Prop :=
  respond s = some t ∧
    (((s.pc = 0x5300 ∧ s.regs 12 = 0) ∨
      (s.pc = 0x5500 ∧ s.regs 1 = coreRV64PrevectorChangeBase + 112) ∨
      (s.pc = 0x5600 ∧ s.regs 1 = coreRV64EvalCheckSigBase + 604 ∧
        s.regs 10 = signatureBuffer)) ∧ t.mem = s.mem ∨
    s.pc = 0x5700 ∧ t = move s ∧
      Span permissions.readable (s.regs 11) (s.regs 12).toNat ∧
      Span permissions.writable (s.regs 10) (s.regs 12).toNat ∧
      DisjointRead (s.regs 10) (s.regs 12).toNat (s.regs 11) (s.regs 12).toNat)

variable {s t : State}

/-- Each resolved response starts at an even PC. -/
theorem Service.even (run : Service s t) : s.pc.toNat % 2 = 0 := by
  rcases run.2 with ⟨⟨pc, _⟩ | ⟨pc, _⟩ | ⟨pc, _⟩, _⟩ | ⟨pc, _⟩ <;> rw [pc] <;> decide

/-- No byte written by the checked copy can lie in executable
memory. The other three responses preserve the whole memory. -/
theorem Service.keeps (run : Service s t) :
    Tokenizer.Keeps permissions.executable s.mem t.mem := by
  rcases run.2 with ⟨_, same⟩ | ⟨_, rfl, _, write, _⟩
  · rw [same]
    exact fun _ _ => rfl
  intro x text
  dsimp only [move]
  apply ite_eq_right
  intro hit
  have changed := write.2 _ hit
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at changed
  exact permissions.protectedCode x text changed

/-- All text and alignment certificates survive a resolved response. -/
theorem Service.loaded (run : Service s t) (before : Loaded permissions Images s.mem) :
    Loaded permissions Images t.mem := by
  intro a code part
  obtain ⟨ex, bytes, cert⟩ := before a code part
  exact ⟨ex, run.keeps.mapped ex.2 bytes, cert⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Service.even
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Service.keeps
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.Service.loaded

end BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash
