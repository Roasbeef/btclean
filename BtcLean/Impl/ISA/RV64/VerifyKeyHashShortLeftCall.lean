import BtcLean.Impl.ISA.RV64.VerifyKeyHashShortScan

/-!
  # The first variable-width RV64 copy request

  The nonzero byte ends the padding loop. The linked call
  right-aligns the remaining bytes in the lower 32-byte slot.

  Checked claims:
  * The source, destination, count and return link match the reached call.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Short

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


/-- Both copies end at the last byte of their assigned slot. The
second input starts at the actual tagged position plus its padding. -/
def Args (upper : Bool) (ptr : Word) (n : Nat) (q : Nat → Word) : Prop :=
  q 1 = scalarLink upper ∧ q 2 = derFrame ∧
    q 10 = scalarTarget upper + word (32 - n) ∧ q 11 = ptr ∧ q 12 = word n

/-- A nonempty significant part whose first byte is nonzero
supplies a nonzero load in the original signature memory. -/
theorem nonzeroHead {stop : Word} (range : Core.ScriptRange m ptr stop body)
    (pos : 0 < body.length) (nonzero : body.head? ≠ some 0) : readLE m ptr 1 ≠ 0 := by
  cases body with
  | nil => contradiction
  | cons b bs =>
    rw [range.opcode]
    intro eq
    apply nonzero
    have hz := congrArg BitVec.toNat eq
    simp [word] at hz
    exact congrArg some (UInt8.toNat_inj.mp (by change b.toNat = 0; omega))

/-- The first nonzero byte selects the copy branch for lengths
through 32 and sets the right-aligned destination and source. -/
theorem leftCall {old : Nat → Word} {n : Nat}
    (mapped : Text.Mapped coreRV64ParseDerLaxBase coreRV64ParseDerLax m)
    (ex : TextAccess permissions coreRV64ParseDerLaxBase coreRV64ParseDerLax.size)
    (atByte : Cursor false r old q ptr n) (fit : 0 < n ∧ n ≤ 32)
    (access : DataAccess permissions.readable ptr 1) (head : readLE m ptr 1 ≠ 0) :
    CheckedArrives permissions ⟨site false, q, m⟩ (fun t =>
      t.pc = coreRV64MemcpyPLTBase ∧ Args false ptr n t.regs ∧ PairHeld r t.regs ∧
      t.regs 22 = old 22 ∧ t.regs 23 = old 23 ∧ t.mem = m) := by
  obtain ⟨held, src, _, len, off, count⟩ := atByte
  rw [show site false = coreRV64ParseDerLaxBase + 284 from rfl]
  rv_window mapped ex
  rw [src]
  refine ⟨access, ?_⟩
  rw [ite_eq_left (bne_iff_ne.mpr head)]
  rv_window mapped ex
  rw [len, ite_eq_left (by simp [word]; omega)]
  rv_window mapped ex
  rw [held.2.2.2.2, len]
  refine ⟨_, .refl, rfl, ⟨rfl, held.1.1, ?_, src, len⟩, held, off, count, rfl⟩
  change derInput - word n + 32 = derInput + word (32 - n)
  have add : word (32 - n) + word n = 32 := by
    rw [word, word, ← BitVec.ofNat_add, Nat.sub_add_cancel fit.2]
    rfl
  rw [← add]
  abel

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Short
