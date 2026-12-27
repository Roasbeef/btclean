import BtcLean.Impl.ISA.RV64.EcdsaCall
import BtcLean.Impl.ISA.RV64.WitnessSigCheckReplied

/-!
  # The code and constants of ecdsaVerify in btcd on RV64

  The callers of CheckSignature keep the code of ecdsaVerify, the image of the
  secp256k1 package and the flag of the write barrier among their inputs.

  Checked claims:
  * These facts stay true while the inputs do, also with more inputs.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessVerify

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages

/-- The code of ecdsaVerify, the image of its package and the flag of the write
barrier are inputs. -/
structure EcdsaCode (p : Permissions) (I : Word → Prop) (V : Service) (start : Memory) :
    Prop where
  /-- The code of ecdsaVerify is linked. -/
  code : Linked p I start (btcdRV64ECDSAVerifyBase, btcdRV64ECDSAVerify)
  /-- The code and the constants of the package are in place. -/
  image : ∀ x, V.image x → p.readable x ∧ I x ∧ start x = V.bytes x
  /-- The write barrier is off. -/
  barrier : Span p.readable btcdRV64Barrier 4 ∧ Span I btcdRV64Barrier 4 ∧
    readLE start btcdRV64Barrier 4 = 0

/-- These facts stay true while the inputs do, also with more inputs. -/
theorem EcdsaCode.now {p : Permissions} {V : Service} {I J : Word → Prop} {start heap : Memory}
    (h : EcdsaCode p I V start) (sub : ∀ x, I x → J x) (same : ∀ x, I x → heap x = start x) :
    EcdsaCode p J V heap where
  code := linkedMore h.code sub same
  image x mem := by
    obtain ⟨read, inside, eq⟩ := h.image x mem
    exact ⟨read, sub x inside, (same x inside).trans eq⟩
  barrier := ⟨h.barrier.1, h.barrier.2.1.mono sub,
    (Taproot.read_kept same h.barrier.2.1).trans h.barrier.2.2⟩

end BtcLean.Impl.ISA.RV64.WitnessVerify
