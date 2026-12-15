import BtcLean.Impl.ISA.Spend.SignaturePush
import BtcLean.Impl.ISA.Core.SequencePoolLayout
import BtcLean.Impl.ISA.Core.Storage

/-!
  # The capacity of a signature push in Core

  Both targets append the entire signature at the end of its header.
  Growth requests the final size plus half that size, rounded down.
  The allocation must leave room for the byte just past the payload.

  Checked claims:
  * The complete encoding fits inline exactly through length 27.
  * The larger requests use 43 to 784 bytes, strictly more than the payload and header.
  * The arithmetic and length bias are exact on both word widths.
  * A separate aligned pool region can hold every such request.
-/

namespace BtcLean.Impl.ISA

open BtcLean.Impl.Btcd.RiscV (Word)
open Tokenizer (word)
open BtcLean.Script

namespace Spend

variable {bytes : List UInt8} {total : Nat}

/-- The number of bytes requested on the growth path, including spare capacity. -/
def signatureCapacity (total : Nat) : Nat := total + total / 2

/-- Every legal element, including its header, needs at most 523 bytes. -/
theorem signatureTotal (limit : bytes.length ≤ 520) :
    (pushEncoding bytes).length ≤ 523 := by
  rw [signaturePush_length limit]
  split_ifs <;> omega

/-- The encoded signature exceeds the inline space exactly when the
payload alone exceeds 27 bytes. -/
theorem signatureGrowth (limit : bytes.length ≤ 520) :
    28 < (pushEncoding bytes).length ↔ 27 < bytes.length := by
  rw [signaturePush_length limit]
  split_ifs <;> omega

/-- The request always includes at least one spare byte and fits in the
reserved 784-byte region. -/
theorem signatureCapacity_bounds (large : 28 < total) (limit : total ≤ 523) :
    43 ≤ signatureCapacity total ∧ signatureCapacity total ≤ 784 ∧
    total < signatureCapacity total := by
  unfold signatureCapacity
  omega

/-- Both endpoint requests compute the exact minimum and maximum capacity. -/
theorem signatureCapacity_edges :
    signatureCapacity 29 = 43 ∧ signatureCapacity 523 = 784 := by decide

/-- Either zero extension or sign extension of a size or capacity
recovers its full unsigned word. -/
theorem signatureWord (limit : total ≤ 784) :
    ((word total).truncate 32).zeroExtend 64 = word total ∧
    ((word total).truncate 32).signExtend 64 = word total :=
  ⟨Core.Count.zeroWord (by omega), Tokenizer.extend_small (by omega)⟩

/-- Shifting the exact total right by one bit gives the natural half
used in the allocation request. -/
theorem signatureHalf (limit : total ≤ 523) :
    word total >>> 1 = word (total / 2) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, word, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  omega

/-- The sum of the length and its unsigned half gives the capacity word. -/
theorem signatureCapacity_word (limit : total ≤ 523) :
    word total + (word total >>> 1) = word (signatureCapacity total) := by
  rw [signatureHalf limit, signatureCapacity, word, word, word, BitVec.ofNat_add]

/-- Adding the 29-byte external-storage bias gives the exact field value.
Both instruction widths recover it from its four-byte store. -/
theorem signatureBiased (limit : total ≤ 523) :
    word total + 29 = word (total + 29) ∧
    ((word (total + 29)).truncate 32).zeroExtend 64 = word (total + 29) ∧
    ((word (total + 29)).truncate 32).signExtend 64 = word (total + 29) := by
  refine ⟨?_, signatureWord (by omega)⟩
  rw [word, word, BitVec.ofNat_add]
  rfl

end Spend

namespace Core.SequencePool

/-- The first signature push that outgrows its inline representation
uses a separate region above the reader slots. -/
def signatureBuffer : Word := 0x4600000

/-- Under the pool access bounds and a live set below the reserved
region, the exact growth request has fresh aligned storage. -/
theorem signatureFresh {live readable writable : Word → Prop} {total : Nat}
    (access : Access readable writable) (large : 28 < total) (limit : total ≤ 523)
    (below : ∀ a, live a → a.toNat < signatureBuffer.toNat) :
    Heap.Fresh live readable writable 0 0 signatureBuffer (Spend.signatureCapacity total) := by
  refine space access (by decide) ?_ (by decide) ?_
  · have bound := (Spend.signatureCapacity_bounds large limit).2.1
    exact Nat.le_trans (Nat.add_le_add_left bound _) (by decide)
  intro a lo _ taken
  exact Nat.not_lt.mpr lo (below a taken)

end Core.SequencePool

end BtcLean.Impl.ISA
