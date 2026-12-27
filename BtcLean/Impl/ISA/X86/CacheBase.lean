import BtcLean.Impl.ISA.CoreSignatureImages
import BtcLean.Impl.ISA.CoreTaprootImages
import BtcLean.Impl.ISA.X86.CallSite
import BtcLean.Impl.ISA.X86.SchnorrHashStage
import BtcLean.Impl.ISA.X86.WalkTactic

/-!
  # The verifiers of Core's base class on x86-64

  The caching verifiers call the functions of
  GenericTransactionSignatureChecker by their addresses. Each one checks the
  stack guard, releases its frame and jumps to the method of the key. The
  method then returns to the caller of the base class.

  Checked claims:
  * The method starts with the caller's stack pointer and return link, and
    with the key, the hash and the signature in its argument registers.
  * Only the released frame changes.
-/

namespace BtcLean.Impl.ISA.X86.CacheBase

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {sp fs : Word} {m : Memory} {r : Nat → Word} {f : Flags}

/-- The state in which the method of the key starts. The frame of the base
class started at `sp`. -/
structure Passed (sp fs : Word) (r : Nat → Word) (m : Memory) (pc : Word) (u : State) : Prop where
  /-- Control is at the method. -/
  pc : u.pc = pc
  /-- The frame is released. -/
  top : u.regs 4 = sp + 24#64
  /-- The callee-saved registers have their values. -/
  kept : ∀ j ∈ calleeSaved, u.regs j = r j
  /-- The thread base. -/
  tls : u.fsBase = fs
  /-- Only the frame changes. -/
  mem : Changes (spots sp [(0#64, 24)]) m u.mem

/-- VerifyECDSASignature starts CPubKey::Verify. -/
theorem ecdsaPassed
    (text : Mapped coreAMD64VerifyECDSASignatureBase coreAMD64VerifyECDSASignature m ∧
      UserSpan p.executable coreAMD64VerifyECDSASignatureBase coreAMD64VerifyECDSASignature.size)
    (room : StackRoom p 0 24 8 sp) (top : r 4 = sp + 24#64)
    (guarded : UserSpan p.readable (fs + 40#64) 8)
    (away : DisjointRead (sp - BitVec.ofNat 64 0) 32 (fs + 40#64) 8) :
    CheckedArrives p ⟨coreAMD64VerifyECDSASignatureBase, r, f, m, fs⟩ (fun u =>
      Passed sp fs r m coreAMD64PubKeyVerifyBase u ∧
      u.regs 7 = r 2 ∧ u.regs 6 = r 1 ∧ u.regs 2 = r 6) := by
  obtain ⟨code, ex⟩ := text
  x86_walk code ex room [top, StackReads.foreign away, beq_self_eq_true, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte]
  refine ⟨by dsimp only; decide, _, .refl, ⟨?_, rfl, ?_, rfl, ?_⟩, rfl, rfl, rfl⟩
  · dsimp only; decide
  · simp [calleeSaved, put_apply]
  · spot_changes

/-- VerifySchnorrSignature starts XOnlyPubKey::VerifySchnorr. -/
theorem schnorrPassed
    (text : Mapped coreAMD64VerifySchnorrSignatureBase coreAMD64VerifySchnorrSignature m ∧
      UserSpan p.executable coreAMD64VerifySchnorrSignatureBase
        coreAMD64VerifySchnorrSignature.size)
    (room : StackRoom p 0 24 8 sp) (top : r 4 = sp + 24#64)
    (guarded : UserSpan p.readable (fs + 40#64) 8)
    (away : DisjointRead (sp - BitVec.ofNat 64 0) 32 (fs + 40#64) 8) :
    CheckedArrives p ⟨coreAMD64VerifySchnorrSignatureBase, r, f, m, fs⟩ (fun u =>
      Passed sp fs r m coreAMD64XOnlyVerifySchnorrBase u ∧
      u.regs 7 = r 1 ∧ u.regs 6 = r 8 ∧ u.regs 2 = r 6 ∧ u.regs 1 = r 2) := by
  obtain ⟨code, ex⟩ := text
  x86_walk code ex room [top, StackReads.foreign away, beq_self_eq_true, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte]
  refine ⟨by dsimp only; decide, _, .refl, ⟨?_, rfl, ?_, rfl, ?_⟩, rfl, rfl, rfl, rfl⟩
  · dsimp only; decide
  · simp [calleeSaved, put_apply]
  · spot_changes

end BtcLean.Impl.ISA.X86.CacheBase
