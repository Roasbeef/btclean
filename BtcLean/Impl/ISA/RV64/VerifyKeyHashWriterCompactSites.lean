import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterCompactStart

/-!
  # The RV64 length and payload slots

  Short values use one call. A larger value uses a one-byte tag
  followed by a call on the low two or four bytes of the count.
  The two encodings use separate locals and links.

  Checked claims:
  * The argument stores are confined to the low 24 bytes.
  * Each return point is executable in the loaded helper.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access readable writable executable imageIndex)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)
open Core.Legacy (transaction HeaderAt caller)

set_option maxRecDepth 65536

variable {nested : Bool}
variable {r q : Nat → Word} {m heap : Memory} {s t u v w : State}
variable {hash bytes : List UInt8} {ret : Word} {n : Nat}

/-- The first write returns to the epilogue jump or to payload setup. -/
def firstLink (n : Nat) : Word :=
  coreRV64WriteCompactSizeBase + (if n < 253 then 174 else if n < 2 ^ 16 then 134 else 74)

/-- The slot for the short count, FD marker or FE marker. -/
def firstSlot (n : Nat) (nested : Bool := false) : Word :=
  countFrame nested + (if n < 253 then 6 else if n < 2 ^ 16 then 7 else 9)

/-- The first one-byte store takes either the count or a length marker. -/
def firstByte (n : Nat) : Word :=
  if n < 253 then word n else if n < 2 ^ 16 then -3 else -2

/-- The payload call returns to the epilogue jump or its first load. -/
def payloadLink (n : Nat) : Word :=
  coreRV64WriteCompactSizeBase + (if n < 2 ^ 16 then 154 else 90)

/-- The two-byte and four-byte payloads use offsets ten and twelve. -/
def payloadSlot (n : Nat) (nested : Bool := false) : Word :=
  countFrame nested + (if n < 2 ^ 16 then 10 else 12)

/-- A payload is a halfword below 65536 and a word above it. -/
def payloadSize (n : Nat) : Nat := if n < 2 ^ 16 then 2 else 4

/-- The one-byte store stays below the first save. -/
theorem firstSlot_frame (m : Memory) (n : Nat) :
    Framed m (storeLE 1 m (firstSlot n nested) (firstByte n)) (countFrame nested) 24 := by
  apply Framed.write _ (fun _ _ _ => rfl)
  split_ifs <;> cases nested <;> decide

/-- The second store stays below the first save for either width. -/
theorem payloadSlot_frame (m : Memory) (n : Nat) :
    Framed m (storeLE (payloadSize n) m (payloadSlot n nested) (word n))
      (countFrame nested) 24 := by
  apply Framed.write _ (fun _ _ _ => rfl)
  unfold payloadSize
  split <;> cases nested <;> decide

/-- The first call returns to an executable instruction in the encoder. -/
theorem firstLink_access
    (ex : TextAccess permissions coreRV64WriteCompactSizeBase coreRV64WriteCompactSize.size)
    (n : Nat) : TextAccess permissions (firstLink n) 2 := by
  unfold firstLink
  split_ifs
  · exact ⟨by decide, ex.2.field 174 2 (by decide)⟩
  · exact ⟨by decide, ex.2.field 134 2 (by decide)⟩
  exact ⟨by decide, ex.2.field 74 2 (by decide)⟩

/-- The second call returns to an executable instruction in the encoder. -/
theorem payloadLink_access
    (ex : TextAccess permissions coreRV64WriteCompactSizeBase coreRV64WriteCompactSize.size)
    (n : Nat) : TextAccess permissions (payloadLink n) 2 := by
  unfold payloadLink
  split
  · exact ⟨by decide, ex.2.field 154 2 (by decide)⟩
  exact ⟨by decide, ex.2.field 90 2 (by decide)⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter
