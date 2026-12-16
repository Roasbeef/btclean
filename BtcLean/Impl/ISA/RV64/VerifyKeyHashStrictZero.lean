import BtcLean.Impl.ISA.RV64.VerifyKeyHashStrictTransfer

/-!
  # Both RV64 scans can finish with no significant bytes

  A minimal zero uses a one-byte payload. Consuming that byte
  leads to a zero-count copy without a further byte load.

  Checked claims:
  * The left and right calls each receive the end pointer and count zero.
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

/-- The sole zero of the left INTEGER is consumed before the linked
copy. The source advances by one and the destination ends its slot. -/
theorem leftZero {old : Nat → Word}
    (mapped : Text.Mapped coreRV64ParseDerLaxBase coreRV64ParseDerLax m)
    (ex : TextAccess permissions coreRV64ParseDerLaxBase coreRV64ParseDerLax.size)
    (atByte : Cursor false r old q ptr 1)
    (access : DataAccess permissions.readable ptr 1) (head : readLE m ptr 1 = 0) :
    CheckedArrives permissions ⟨site false, q, m⟩ (fun t =>
      t.pc = coreRV64MemcpyPLTBase ∧ Args false (ptr + 1) 0 t.regs ∧ PairHeld r t.regs ∧
      t.regs 22 = old 22 ∧ t.regs 23 = old 23 ∧ t.mem = m) := by
  obtain ⟨held, src, off, len, idx, count⟩ := atByte
  rw [show site false = coreRV64ParseDerLaxBase + 284 from rfl]
  rv_window mapped ex
  rw [src, head]
  refine ⟨access, ?_⟩
  rw [ite_eq_right (by decide)]
  rv_window mapped ex
  rw [len, ite_eq_right (by decide)]
  rv_window mapped ex
  rw [held.2.2.2.2]
  refine ⟨_, .refl, rfl, ⟨rfl, held.1.1, rfl, ?_, rfl⟩, held, idx, count, rfl⟩
  change q 9 + (q 15 + 1) = ptr + 1
  rw [← BitVec.add_assoc, off, src]

/-- A zero in the second INTEGER reaches the second copy with
count zero. The original overflow marker is preserved. -/
theorem rightZero
    (mapped : Text.Mapped coreRV64ParseDerLaxBase coreRV64ParseDerLax m)
    (ex : TextAccess permissions coreRV64ParseDerLaxBase coreRV64ParseDerLax.size)
    (held : PairHeld r q) (src : q 9 + q 22 = ptr) (len : q 23 = word 1)
    (access : DataAccess permissions.readable ptr 1) (head : readLE m ptr 1 = 0) :
    CheckedArrives permissions ⟨site true, q, m⟩ (fun t =>
      t.pc = coreRV64MemcpyPLTBase ∧ Args true (ptr + 1) 0 t.regs ∧ PairHeld r t.regs ∧
      t.regs 8 = q 8 ∧ t.mem = m) := by
  rw [show site true = coreRV64ParseDerLaxBase + 332 from rfl]
  rv_window mapped ex
  rw [src, head]
  refine ⟨access, ?_⟩
  rw [ite_eq_left (by decide)]
  rv_window mapped ex
  rw [len, ite_eq_left (by decide)]
  rv_window mapped ex
  rw [held.2.2.2.2]
  refine ⟨_, .refl, rfl, ⟨rfl, held.1.1, rfl, ?_, rfl⟩, held, rfl, rfl⟩
  change q 9 + (q 22 + 1) = ptr + 1
  rw [← BitVec.add_assoc, src]

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Strict
