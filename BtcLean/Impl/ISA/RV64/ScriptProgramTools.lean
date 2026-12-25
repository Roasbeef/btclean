import BtcLean.Impl.ISA.RV64.ExecuteMemEqualAny
import BtcLean.Impl.ISA.RV64.ProgramTools
import BtcLean.Impl.ISA.RV64.ShaCalls

/-!
  # The tools of verifyWitnessProgram for a script hash on RV64

  For a program of 32 bytes the function also hashes the script and compares
  the digest. These are the linked code and the calls for that.

  Checked claims:
  * The tools stay valid while the inputs are unchanged, and more inputs do no
    harm.
  * The trampoline to Sum256 keeps the argument registers.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessScriptHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.RV64.Execute (vectorFlag)
open BtcLean.Impl.ISA.RV64.Taproot (Hops)
open BtcLean.Impl.ISA.RV64.WitnessKeyHash (VerifyTools)

variable {p : Permissions} {lib : Library} {H : GoHeap} {I J : Word → Prop} {m heap start : Memory}
  {e : Nat}

/-- The code and the runtime calls for a script hash. -/
structure ScriptTools (p : Permissions) (lib : Library) (H : GoHeap) (I : Word → Prop)
    (m : Memory) (e : Nat) : Prop where
  /-- The tools for every program of version zero. -/
  base : VerifyTools p lib H I m e
  /-- The jump to Sum256. -/
  shaJump : Linked p I m (btcdRV64Sha256TrampolineBase, btcdRV64Sha256Trampoline)
  /-- Sum256. -/
  sha : Linked p I m (btcdRV64Sha256Base, btcdRV64Sha256)
  /-- The jump to the comparison of bytes. -/
  equalJump : Linked p I m (btcdRV64MemEqualTrampolineBase, btcdRV64MemEqualTrampoline)
  /-- The comparison of bytes. -/
  equal : Linked p I m (btcdRV64MemEqualBase, btcdRV64MemEqual)
  /-- The processor has no vector instructions. -/
  vector : Constant p I m (vectorFlag, #[0])
  /-- The contract of the SHA-256 calls. -/
  calls : ∃ fee, ShaCalls p lib H e fee

/-- All tools stay valid. -/
theorem ScriptTools.carry (h : ScriptTools p lib H I m e) (sub : ∀ x, I x → J x)
    (same : ∀ x, I x → heap x = m x) : ScriptTools p lib H J heap e where
  base := h.base.carry sub same
  shaJump := h.shaJump.move sub same
  sha := h.sha.move sub same
  equalJump := h.equalJump.move sub same
  equal := h.equal.move sub same
  vector := ⟨h.vector.1, h.vector.2.1.mono sub,
    fun i hi => (same _ (h.vector.2.1.2 i hi)).trans (h.vector.2.2 i hi)⟩
  calls := h.calls

/-- The trampoline to Sum256. -/
theorem hopHash
    (code : Linked p I start (btcdRV64Sha256TrampolineBase, btcdRV64Sha256Trampoline)) :
    Hops p I start btcdRV64Sha256TrampolineBase btcdRV64Sha256Base := by
  intro m r same
  have text := fun i hi => (same _ (code.2.1.2 i hi)).trans (code.2.2 i hi)
  have ex := code.1
  dsimp only at text ex
  change Text.Mapped _ _ m at text
  rv_block text
  exact ⟨_, .refl, by dsimp only; decide, fun k ne => by simp [put_apply, ne], rfl⟩

end BtcLean.Impl.ISA.RV64.WitnessScriptHash
