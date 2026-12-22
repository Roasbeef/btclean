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
  | .tooShort => (0x5a58cc, 0xacd165, 35)
  | .tooLong => (0x5a58ef, 0xacd188, 35)
  | .sequenceTag => (0x5aca44, 0xad4306, 42)
  | .sequenceLength => (0x5a093e, 0xac81d7, 31)
  | .missingSTag => (0x5af474, 0xad6d8c, 45)
  | .missingSLength => (0x5a7a16, 0xacf28b, 37)
  | .totalLength => (0x5a7a3b, 0xacf2b0, 37)
  | .rTag => (0x5ae7bb, 0xad60d3, 44)
  | .emptyR => (0x5a7a60, 0xacf2d5, 37)
  | .negativeR => (0x5a47c9, 0xacc062, 34)
  | .paddedR => (0x5b2981, 0xada299, 49)
  | .sTag => (0x5ae7e7, 0xad60ff, 44)
  | .emptyS => (0x5a7a85, 0xacf2fa, 37)
  | .negativeS => (0x5a47eb, 0xacc084, 34)
  | .paddedS => (0x5b29b2, 0xada2ca, 49)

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
