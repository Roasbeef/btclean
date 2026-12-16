import BtcLean.Impl.ISA.RV64.VerifyKeyHashPubRight
import BtcLean.Impl.ISA.RV64.VerifyKeyHashPubDerEmpty
import BtcLean.Impl.ISA.Core.SecpReadback

/-!
  # The RV64 compact parser call for two scalars

  The return from the second copy leaves the size flag at zero.
  The next call reloads the read-only context and passes the
  newly populated array to the same compact parser.

  Checked claims:
  * The linked call preserves both payloads and the entire caller frame.
  * The success branch returns one from the actual DER function.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {ptr address array : Word}
  {hash signature key : List UInt8} {s t u v w : State} {digest : Hash256}

open BtcLean.Secp256k1
open Core.SecpParse (KeyResult keyResult keyCode keyOutput keyOutput_length ZeroResult zero)
open VerifySequenceFixture (readable writable executable)

variable {encode : Point → Vector UInt8 64} {output : List UInt8} {code : Nat}

open Core.SequencePool (signatureBuffer)
variable {a b c out : State}

open Core.SecpParse (Pair32 CompactResult compactCode compactOutput)
open VerifySequencePool (respond move)
open BtcLean.Impl.ISA.TokenizerImages

variable {left right body : List UInt8} {p z y x d e f g : State}

open Core.SecpParse (compactResult NormalizeResult VerifyResult Faithful)
variable {sig : Nat → Nat → Vector UInt8 64} {pairBytes normBytes keyBytes : List UInt8}

/-- The compact parser receives the installed context, the caller's
signature object and the newly filled temporary array. -/
theorem derPairCall
    (mapped : Text.Mapped coreRV64ParseDerLaxBase coreRV64ParseDerLax m)
    (ex : TextAccess permissions coreRV64ParseDerLaxBase coreRV64ParseDerLax.size)
    (held : PairHeld r q) (flag : q 8 = 0)
    (slot : readLE m coreRV64SecpContextSlotBase 8 = coreRV64SecpContextBase) :
    CheckedArrives permissions ⟨coreRV64ParseDerLaxBase + 550, q, m⟩ (fun t =>
      t.pc = coreRV64SecpParseCompactBase ∧ t.regs 1 = coreRV64ParseDerLaxBase + 564 ∧
      t.regs 10 = coreRV64SecpContextBase ∧ t.regs 11 = sigObject ∧ t.regs 12 = derInput ∧
      DerLive r t.regs ∧ t.mem = m) := by
  rv_window mapped ex
  rw [held.2.2.2.1, slot]
  refine ⟨access (by decide), ?_⟩
  rw [flag, ite_eq_right (by decide)]
  rv_window mapped ex
  exact ⟨_, .refl, rfl, rfl, rfl, held.2.2.1, held.2.2.2.2, held.1, rfl⟩

/-- A successful compact response reaches the checked guard, restores
all saved words and returns one through the caller's own link. -/
theorem derGood
    (mapped : Text.Mapped coreRV64ParseDerLaxBase coreRV64ParseDerLax m)
    (ex : TextAccess permissions coreRV64ParseDerLaxBase coreRV64ParseDerLax.size)
    (live : DerLive r q) (saved : DerSaved r m)
    (top : r 2 = pubFrame) (even : r 1 &&& ~~~1 = r 1)
    (guard : readLE m 0x6028 8 = 0xc0ffee) (ok : q 10 = 1) :
    Returns permissions ⟨coreRV64ParseDerLaxBase + 564, q, m⟩ (fun t =>
      t.pc = r 1 ∧ GetOp.Restored r t.regs ∧ t.regs 10 = 1 ∧ t.mem = m) := by
  have exec : Need (some permissions)
      (fun p => TextAccess p coreRV64ParseDerLaxBase coreRV64ParseDerLax.size) :=
    Need.some.mpr ex
  change RunToRetC (some permissions) _ _
  rv_block mapped
  rw [ok, ite_eq_right (by decide)]
  rv_block mapped
  exact derReturn (q := put q 10 1) mapped ex live saved top even guard

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
