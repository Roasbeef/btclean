import BtcLean.Impl.ISA.RV64.VerifyKeyHashStrictTransfer
import BtcLean.Impl.ISA.RV64.VerifyKeyHashPubPair

/-!
  # Two RV64 compact parser return links

  A width failure and a compact range failure both reach the
  same eight zero stores. The second call uses its own link.
  The DER status is distinct from the later ECDSA result.

  Checked claims:
  * The two compact calls return through different checked instructions.
  * Each clearing call uses the same object and replaces all 64 temporary bytes.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Strict

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access readable writable executable imageIndex)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {s t u v w : State}

open BtcLean.Secp256k1
open Core.SequencePool (signatureBuffer)
open Core.SecpParse (ShortPair shortContent shortBody compactField shortByte)
open VerifySequencePool (respond move)
open BtcLean.Impl.ISA.TokenizerImages

variable {ptr address array : Word} {hash signature key : List UInt8} {digest : Hash256}
  {encode : Point → Vector UInt8 64} {a b c d e f g : State} {left right body : List UInt8}
  {pad skip : Nat}

open Core.SecpParse (StrictFields StrictPart keptDigits)
open Short (Args Moved EmptySlot Cursor site payload nonzeroHead)

/-- The filled compact call sees the actual lower and upper slots.
The saved argument registers survive in case the service reports zero. -/
theorem filledCall
    (mapped : Text.Mapped coreRV64ParseDerLaxBase coreRV64ParseDerLax m)
    (ex : TextAccess permissions coreRV64ParseDerLaxBase coreRV64ParseDerLax.size)
    (held : PairHeld r q) (flag : q 8 = 0)
    (slot : readLE m coreRV64SecpContextSlotBase 8 = coreRV64SecpContextBase) :
    CheckedArrives permissions ⟨coreRV64ParseDerLaxBase + 550, q, m⟩ (fun t =>
      t.pc = coreRV64SecpParseCompactBase ∧ t.regs 1 = coreRV64ParseDerLaxBase + 564 ∧
      t.regs 10 = coreRV64SecpContextBase ∧ t.regs 11 = sigObject ∧ t.regs 12 = derInput ∧
      PairHeld r t.regs ∧ t.mem = m) := by
  rv_window mapped ex
  rw [held.2.2.2.1, slot]
  refine ⟨access (by decide), ?_⟩
  rw [flag, ite_eq_right (by decide)]
  rv_window mapped ex
  exact ⟨_, .refl, rfl, rfl, rfl, held.2.2.1, held.2.2.2.2, held, rfl⟩

/-- A compact response with status zero branches back to the same
clearing block used by the two earlier width checks. -/
theorem declined
    (mapped : Text.Mapped coreRV64ParseDerLaxBase coreRV64ParseDerLax m)
    (ex : TextAccess permissions coreRV64ParseDerLaxBase coreRV64ParseDerLax.size)
    (held : PairHeld r q) (bad : q 10 = 0) :
    CheckedArrives permissions ⟨coreRV64ParseDerLaxBase + 564, q, m⟩ (fun t =>
      t.pc = coreRV64ParseDerLaxBase + 350 ∧ PairHeld r t.regs ∧ t.mem = m) := by
  rv_window mapped ex
  rw [bad, ite_eq_left (by decide)]
  exact ⟨_, .refl, rfl, held, rfl⟩

/-- The clearing block overwrites all eight doublewords and reaches
the relocated compact parser with the same destination and context. -/
theorem clearCall
    (mapped : Text.Mapped coreRV64ParseDerLaxBase coreRV64ParseDerLax m)
    (ex : TextAccess permissions coreRV64ParseDerLaxBase coreRV64ParseDerLax.size)
    (held : PairHeld r q)
    (slot : readLE m coreRV64SecpContextSlotBase 8 = coreRV64SecpContextBase) :
    CheckedArrives permissions ⟨coreRV64ParseDerLaxBase + 350, q, m⟩ (fun t =>
      t.pc = coreRV64SecpParseCompactBase ∧ t.regs 1 = coreRV64ParseDerLaxBase + 392 ∧
      t.regs 10 = coreRV64SecpContextBase ∧ t.regs 11 = sigObject ∧ t.regs 12 = derInput ∧
      PairHeld r t.regs ∧ t.mem = derZero m) := by
  rv_window mapped ex
  rw [held.2.2.2.1, slot]
  refine ⟨access (by decide), ?_⟩
  have sp := held.1.1
  have tmp := held.2.2.2.2
  rv_stores mapped ex as current with [sp, tmp]
  exact ⟨_, .refl, rfl, rfl, rfl, held.2.2.1, rfl, held, rfl⟩

/-- The return from the clearing call reports DER success and
restores the same registers as the positive compact return. -/
theorem clearReturn
    (mapped : Text.Mapped coreRV64ParseDerLaxBase coreRV64ParseDerLax m)
    (ex : TextAccess permissions coreRV64ParseDerLaxBase coreRV64ParseDerLax.size)
    (live : DerLive r q) (saved : DerSaved r m)
    (top : r 2 = pubFrame) (even : r 1 &&& ~~~1 = r 1)
    (guard : readLE m 0x6028 8 = 0xc0ffee) :
    Returns permissions ⟨coreRV64ParseDerLaxBase + 392, q, m⟩ (fun t =>
      t.pc = r 1 ∧ GetOp.Restored r t.regs ∧ t.regs 10 = 1 ∧ t.mem = m) := by
  have exec : Need (some permissions)
      (fun p => TextAccess p coreRV64ParseDerLaxBase coreRV64ParseDerLax.size) :=
    Need.some.mpr ex
  change RunToRetC (some permissions) _ _
  rv_block mapped
  exact derReturn (q := put q 10 1) mapped ex live saved top even guard

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Strict
