import BtcLean.Impl.ISA.RV64.ExecuteVerifierPublish
import BtcLean.Impl.ISA.RV64.ExecuteVerifierTest

/-!
  # The verifier tag write and constructor returns on RV64

  Checked claims:
  * The success branch tags the cleared object before the payload copy.
  * Both exits follow the saved link back to opcodeCheckSig.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r q : Nat → Word}
  {sp vm ra g : Word} {s t u v : State}

/-- A successful constructor stores tag one at the start of the
cleared result and computes the address of its payload. -/
theorem verifierTag
    (mapped : Mapped btcdRV64NewBaseSigVerifierBase btcdRV64NewBaseSigVerifier m)
    (ex : TextAccess p btcdRV64NewBaseSigVerifierBase btcdRV64NewBaseSigVerifier.size)
    (safe : DisjointRead sp 584 btcdRV64NewBaseSigVerifierBase btcdRV64NewBaseSigVerifier.size)
    (write : Span p.writable sp 584) (aligned : sp.toNat % 8 = 0)
    (top : r 2 = sp) (src : r 6 = sp + 64) :
    CheckedArrives p ⟨btcdRV64NewBaseSigVerifierBase + 426, r, m⟩ (fun t =>
      t.pc = btcdRV64NewBaseSigVerifierBase + 436 ∧
      t.mem = storeLE 1 m (sp + 296) 1 ∧ t.regs 2 = sp ∧
      t.regs 27 = r 27 ∧ t.regs 6 = sp + 64 ∧ t.regs 7 = sp + 304) := by
  rv_block mapped
  rw [top]
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  have mapped := mapped.afterStore 1 1 (safe.storeField 296 1 (by decide))
  rv_block mapped 436
  simp only [top]
  exact ⟨_, .refl, rfl, rfl, top, rfl, src, rfl⟩

/-- The opcode resumes at its actual link with its original stack and
thread pointers and the two words returned by the constructor. -/
def ConstructorBack (m : Memory) (sp g tag obj : Word) (s : State) : Prop :=
  s.pc = btcdRV64OpcodeCheckSigBase + 1728 ∧ s.mem = m ∧
  s.regs 2 = sp + 288 ∧ s.regs 27 = g ∧ s.regs 10 = tag ∧ s.regs 11 = obj

/-- The two checked exits reload the saved opcode link and return
the original parse error or a nil interface. -/
theorem verifierExit
    (mapped : Mapped btcdRV64NewBaseSigVerifierBase btcdRV64NewBaseSigVerifier m)
    (ex : TextAccess p btcdRV64NewBaseSigVerifierBase btcdRV64NewBaseSigVerifier.size)
    (read : DataAccess p.readable sp 8)
    (saved : readLE m sp 8 = btcdRV64OpcodeCheckSigBase + 1728)
    (top : r 2 = sp) (ok : Bool) :
    RunToRet (some p)
      ⟨btcdRV64NewBaseSigVerifierBase + (if ok then 548 else 350), r, m⟩
      (ConstructorBack m sp (r 27) (if ok then 0 else r 22) (if ok then 0 else r 23)) := by
  have access : Need (some p) (fun p => TextAccess p btcdRV64NewBaseSigVerifierBase
      btcdRV64NewBaseSigVerifier.size) := Need.some.mpr ex
  unfold ConstructorBack
  cases ok <;> simp only [Bool.false_eq_true, ↓reduceIte]
  all_goals
    rv_block mapped
    rw [top, saved]
    exact ⟨read, by decide, trivial, rfl, trivial⟩

end BtcLean.Impl.ISA.RV64.Execute
