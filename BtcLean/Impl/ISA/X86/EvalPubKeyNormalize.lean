import BtcLean.Impl.ISA.X86.EvalPubKeyDer

/-!
  # The x86-64 verifier's normalization call

  The successful DER parser returns a live signature object. The verifier
  passes that same pointer as the input and output of normalization.

  Checked claims:
  * The success path receives the relocated context and the in-place object.
-/

namespace BtcLean.Impl.ISA.X86.Eval.PubKey

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {f : Flags} {r : Nat → Word}
  {sp fs obj : Word}

/-- The parser success branch passes the original signature object to normalization. -/
theorem callNormalize (code : Mapped coreAMD64PubKeyVerifyBase coreAMD64PubKeyVerify m)
    (ex : UserSpan p.executable coreAMD64PubKeyVerifyBase coreAMD64PubKeyVerify.size)
    (parsed : (r 0).truncate 32 = 1)
    (write : UserSpan p.writable (r 4 - 8) 8)
    (read : UserSpan p.readable coreAMD64SecpContextSlotBase 8)
    (slot : readLE m coreAMD64SecpContextSlotBase 8 = coreAMD64SecpContextBase) :
    CheckedArrives p ⟨coreAMD64PubKeyVerifyBase + 165, r, f, m, fs⟩ (fun t =>
      t.pc = coreAMD64SecpSignatureNormalizeBase ∧ t.fsBase = fs ∧
      t.mem = storeLE 8 m (r 4 - 8) (coreAMD64PubKeyVerifyBase + 187) ∧
      t.regs 4 = r 4 - 8 ∧ t.regs 7 = coreAMD64SecpContextBase ∧ t.regs 6 = r 3 ∧
      t.regs 2 = r 3 ∧ t.regs 3 = r 3 ∧ t.regs 5 = r 5 ∧ t.regs 12 = r 12 ∧
      t.regs 13 = r 13 ∧ t.regs 14 = r 14 ∧ t.regs 15 = r 15) := by
  x86_block code
  simp only [parsed]
  rw [ite_eq_right (by decide)]
  x86_block code
  simp only [BitVec.reduceAdd]
  rw [show coreAMD64PubKeyVerifyBase + 7978128#64 = coreAMD64SecpContextSlotBase by decide]
  refine ⟨read, write, ?_⟩
  rw [slot]
  exact ⟨by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.PubKey
