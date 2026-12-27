import BtcLean.Impl.ISA.SignatureCacheImages
import BtcLean.Impl.ISA.X86.CheckSigCheckerCalls

/-!
  # The x86-64 ECDSA checker calls an overriding verifier

  CheckECDSASignature compares the verifier in the method table with the
  function of its own class. It calls any other function through the table.

  Checked claims:
  * The caching verifier receives the checker, the vector, the key and the
    digest.
  * Its answer goes to the same place as the one of the standard verifier.
-/

namespace BtcLean.Impl.ISA.X86.CheckSig

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags} {fs sp checker table : Word}

/-- The digest returns. The verifier of the caching class is called through
the table. -/
theorem askCached (linked : Linked p m) (room : StackRoom p 61440 224 0 sp)
    (top : r 4 = sp - 16#64) (bp : r 5 = sp + 208#64) (object : r 3 = checker)
    (digest : r 12 = sp + 48#64) (vec : r 13 = sp + 16#64) (key : r 15 = sp + 80#64)
    (method : readLE m checker 8 = table) (read : UserSpan p.readable checker 8)
    (entry : readLE m (table + 48#64) 8 = coreAMD64CachingVerifyECDSASignatureBase)
    (read2 : UserSpan p.readable (table + 48#64) 8) :
    CheckedArrives p ⟨checkRule + 393, r, f, m, fs⟩ (fun t =>
      Calling sp fs r m coreAMD64CachingVerifyECDSASignatureBase (checkRule + 600) t ∧
      t.regs 7 = checker ∧ t.regs 6 = sp + 16#64 ∧ t.regs 2 = sp + 80#64 ∧
      t.regs 1 = sp + 48#64) := by
  have ex := (linked .checker).2
  replace linked := (linked .checker).1
  simp only [Code.base, Code.image] at linked ex
  have top : r 4 = sp + 18446744073709551600#64 := top.trans (by rw [BitVec.sub_eq_add_neg]; rfl)
  x86_walk linked ex room [top, bp, object, digest, vec, key, method, entry]
  simp (config := { decide := true }) only [↓reduceIte]
  x86_walk linked ex room [top, bp, object, digest, vec, key]
  refine ⟨by dsimp only; decide, _, .refl, ⟨rfl, rfl, by rw [linkSlot_eq], ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [linkSlot_eq]; rfl
  all_goals simp [calleeSaved, put_apply, *]

/-- The verifier returns and the checker goes on behind the direct call. -/
theorem cachedJoined (linked : Linked p m) :
    CheckedArrives p ⟨checkRule + 600, r, f, m, fs⟩ (fun t =>
      t = ⟨checkRule + 432, r, f, m, fs⟩) := by
  have ex := (linked .checker).2
  replace linked := (linked .checker).1
  simp only [Code.base, Code.image] at linked ex
  x86_block linked 432
  exact ⟨by dsimp only; decide, _, .refl, rfl⟩

end BtcLean.Impl.ISA.X86.CheckSig
