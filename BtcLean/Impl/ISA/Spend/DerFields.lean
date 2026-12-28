import BtcLean.Impl.ISA.Spend.DerWords
import BtcLean.Impl.ISA.Spend.Box

/-!
  # The local btcd DER error object

  Both implementations set up the same three words relative to the
  conversion call's stack pointer. The message addresses differ between
  the linked executables. The caller forwards the string header without
  reading the message bytes.

  Checked claims:
  * The local 24-byte object contains the fault code, pointer and length.
  * The three stores cannot disturb bytes outside the local frame.
-/

namespace BtcLean.Impl.ISA.Spend.DerFailure

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open Scan (Framed)
open Tokenizer

/-- The RV64 address, x86-64 address and common length of each linked error message. -/
def message : DerFailure → Word × Word × Word
  | .tooShort => (0x5b7467, 0xadad27, 35)
  | .tooLong => (0x5b748a, 0xadad4a, 35)
  | .sequenceTag => (0x5be651, 0xae1f3a, 42)
  | .sequenceLength => (0x5b2456, 0xad5d16, 31)
  | .missingSTag => (0x5c112d, 0xae4a6c, 45)
  | .missingSLength => (0x5b95f9, 0xadce95, 37)
  | .totalLength => (0x5b961e, 0xadceba, 37)
  | .rTag => (0x5c0447, 0xae3d86, 44)
  | .emptyR => (0x5b9643, 0xadcedf, 37)
  | .negativeR => (0x5b6342, 0xad9c02, 34)
  | .paddedR => (0x5c463a, 0xae7f79, 49)
  | .sTag => (0x5c0473, 0xae3db2, 44)
  | .emptyS => (0x5b9668, 0xadcf04, 37)
  | .negativeS => (0x5b6364, 0xad9c24, 34)
  | .paddedS => (0x5c466b, 0xae7faa, 49)

/-- The three fields of the concrete error the checker passes to the runtime. -/
def localError (m : Memory) (sp ptr : Word) (fault : DerFailure) : Memory :=
  storeLE 8 (storeLE 8 (storeLE 8 m (sp + 24) (word fault.code))
    (sp + 32) ptr) (sp + 40) fault.message.2.2

/-- The local object holds exactly this error number and string header. -/
theorem localError_fields (m : Memory) (sp ptr : Word) (fault : DerFailure) :
    ErrorAt (localError m sp ptr fault) (sp + 24) (word fault.code) ptr fault.message.2.2 := by
  simp (disch := decide) only [ErrorAt, localError, BitVec.add_assoc, BitVec.reduceAdd,
    BitVec.ofNat_eq_ofNat, DisjointRead.read_field, Scan.read_eight, and_self]

/-- Writing this object leaves bytes outside the checker frame unchanged. -/
theorem localError_frame (m : Memory) (sp ptr : Word) (fault : DerFailure) :
    Framed m (localError m sp ptr fault) sp 48 := by
  unfold localError
  iterate 3 apply Framed.write (by decide)
  exact fun _ _ _ => rfl

end BtcLean.Impl.ISA.Spend.DerFailure
