import BtcLean.Impl.ISA.RV64.CoreCheckerCalls
import BtcLean.Impl.ISA.SignatureCacheImages

/-!
  # The RV64 ECDSA checker calls an overriding verifier

  CheckECDSASignature compares the verifier in the method table with the
  function of its own class. It calls any other function through the table.

  Checked claims:
  * The caching verifier receives the checker, the vector, the key and the
    digest.
  * Its answer goes to the same place as the one of the standard verifier.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSpend

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE put_apply)
open BtcLean.Impl.ISA.EvalImages
open CoreSha (saved)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {r : Nat → Word} {sp checker table : Word}

/-- The digest returns. The verifier of the caching class is called through
the table. -/
theorem checkerCached (linked : Linked p m) (top : r 2 = sp) (object : r 8 = checker)
    (vec : r 9 = sp + 8#64) (digest : r 21 = sp + 32#64) (key : r 22 = sp + 64#64)
    (method : readLE m checker 8 = table) (read : DataAccess p.readable checker 8)
    (entry : readLE m (table + 48#64) 8 = coreRV64CachingVerifyECDSASignatureBase)
    (read2 : DataAccess p.readable (table + 48#64) 8) :
    CheckedArrives p ⟨checkRule + 316, r, m⟩ (fun t =>
      Calling sp r m coreRV64CachingVerifyECDSASignatureBase (checkRule + 396) t ∧
      t.regs 10 = checker ∧ t.regs 11 = sp + 8#64 ∧ t.regs 12 = sp + 64#64 ∧
      t.regs 13 = sp + 32#64) := by
  have ex := (linked .checker).2
  replace linked := (linked .checker).1
  simp only [Code.base, Code.image] at linked ex
  have differ : (coreRV64CachingVerifyECDSASignatureBase !=
      coreRV64CheckECDSASignatureBase + 18446744073709540042#64) = true := by decide
  rv_steps 2 linked ex linked [object, method, entry, vec, digest, key, differ, top]
  exact ⟨_, .refl, ⟨by dsimp only; decide, rfl, rfl, top, by
    simp [saved, put_apply, vec]⟩, rfl, rfl, rfl, rfl⟩

/-- The verifier returns and the checker goes on behind the direct call. -/
theorem checkerJoined (linked : Linked p m) :
    CheckedArrives p ⟨checkRule + 396, r, m⟩ (fun t => t.pc = checkRule + 342 ∧ t.mem = m ∧
      ∀ j ≠ 0, t.regs j = r j) := by
  have ex := (linked .checker).2
  replace linked := (linked .checker).1
  simp only [Code.base, Code.image] at linked ex
  rv_steps 1 linked ex linked [] 342
  exact ⟨_, .refl, rfl, rfl, fun j _ => by simp [put_apply]⟩

end BtcLean.Impl.ISA.RV64.CoreSpend
