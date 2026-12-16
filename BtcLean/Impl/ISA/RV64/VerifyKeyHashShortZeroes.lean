import BtcLean.Impl.ISA.RV64.VerifyKeyHashShortCopy

/-!
  # The two RV64 compact slots after initialization

  The compact initializer reads 64 zeros. Neither its output
  object nor its private stack can overwrite that input.

  Checked claims:
  * Each half of the temporary array still contains 32 zero bytes.
  * The first copy leaves all zeros in the upper slot untouched.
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


/-- The selected 32-byte half of the compact temporary contains only zeros. -/
def EmptySlot (upper : Bool) (m : Memory) : Prop :=
  ∀ i, i < 32 → m (scalarTarget upper + word i) = 0

open Core.SecpParse (zero)

/-- Any legal reply preserves the 64 zeros supplied to the first
compact parser call, including bytes outside either later copy. -/
theorem zeroes (init : AtCompact a b) (reply : CompactReply b c) :
    EmptySlot false c.mem ∧ EmptySlot true c.mem := by
  have src := init.request.source.2
  have dst := init.request.apart.1
  have stack := init.request.apart.2.2
  have address := init.entry.2.2.2.2.1
  have full : ∀ i, i < 64 → c.mem (derInput + word i) = 0 := by
    intro i hi
    have bound : i < zero.length := hi
    have keep := reply.answer.frame _ _ (stack.field i 1 (by omega)) (dst.field i 1 (by omega))
    rw [readByte, readByte] at keep
    have same := congrArg (BitVec.truncate 8) keep
    rw [← address]
    have value := src i bound
    simp only [zero, List.getElem_replicate] at value
    have eq : c.mem (b.regs 12 + word i) = b.mem (b.regs 12 + word i) := by
      simpa [word, BitVec.zeroExtend, BitVec.truncate] using same
    exact eq.trans value
  constructor
  · exact fun i hi => full i (by omega)
  intro i hi
  change c.mem (derInput + word 32 + word i) = 0
  rw [BitVec.add_assoc, word, word, ← BitVec.ofNat_add]
  exact full _ (by omega)

/-- Copying the first significant payload retains every zero of the
second slot, including the bytes preceding the second payload. -/
theorem Moved.upperEmpty {n : Nat} (copy : Moved false ptr n s t)
    (empty : EmptySlot true s.mem) : EmptySlot true t.mem := by
  intro i hi
  exact (copy.slot.byte (n := 32) (away (by decide)) hi).trans (empty i hi)

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Short
