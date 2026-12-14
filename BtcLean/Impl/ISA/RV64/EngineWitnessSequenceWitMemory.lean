import BtcLean.Impl.ISA.Spend.SequenceWitnessFields
import BtcLean.Impl.ISA.RV64.EngineWitnessSequenceLimit
import BtcLean.Impl.ISA.RV64.ExecutePushLimitWitness
import BtcLean.Impl.ISA.RV64.ExecutePushAbsent
import BtcLean.Impl.ISA.RV64.ExecutePushUnexpected

/-!
  # An indexed btcd caller with BIP16 and WITNESS

  Install the linked witness helper images at their pinned addresses.
  The selected witness is represented by its count, the only field
  read on this path. Conversion copies the code and string header.
  The strings are never dereferenced. The original fixture supplies
  the type size and DropN string separately from the linked code.

  Checked claims:
  * The caller represents the selected input and witness length.
  * The original locking bytes and selected scriptSig are available.
  * Both the new and the original images fit without overlap.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.SequenceWit

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

variable {i count n : Nat} {bytes : List UInt8} {tokens : List Script.Token}

/-- Set WITNESS and BIP16 while retaining the selected input and locking slice. -/
def regs (i : Nat) (bytes : List UInt8) (j : Nat) : Word :=
  if j = 15 then 4097 else Sequence.regs i bytes j

/-- Add the linked witness images to the existing code and data. -/
def images : List Segment :=
  (EngineWitness.parts.drop 18).take 11 ++
  [.image btcdRV64BuildWitnessProgramBase btcdRV64BuildWitnessProgram] ++
  (EngineWitness.parts.drop 29).take 2 ++
  [.image btcdRV64IsWitnessProgramBase btcdRV64IsWitnessProgram] ++
  EngineWitness.parts.drop 31

/-- The caller supplies the selected script and actual witness count. -/
def parts (i count n : Nat) (bytes : List UInt8) : List Segment :=
  SequenceWitnessFields.parts i count n bytes images

/-- NewEngine and Execute share the initialized memory. -/
def memory (i count n : Nat) (bytes : List UInt8) : Memory := Segment.load (parts i count n bytes)

/-- All input fields and images are ordered and disjoint. -/
theorem ordered (valid : i < count) (fit : count ≤ 2 ^ 21) (small : bytes.length ≤ 10000) :
    Segment.ordered 0 (parts i count n bytes) = true :=
  SequenceWitnessFields.ordered valid fit small (by decide +kernel)

private theorem access (a : Word) (h : a.toNat % 8 = 0) (size : a.toNat + 8 ≤ 0x2000000) :
    DataAccess permissions.readable a 8 :=
  ⟨h, readable (size.trans (by decide))⟩

/-- The constructor sees the selected input and its nil unlocking script. -/
def entry (valid : i < count) (fit : count ≤ 2 ^ 21) (small : bytes.length ≤ 10000) (n : Nat) :
    Spend.Entry (DataAccess permissions.readable) (memory i count n bytes) old
      (regs i bytes 13) (regs i bytes 14) i count 0 :=
  SequenceWitnessFields.entry valid fit (ordered valid fit small) access

/-- All four input fields needed by the helper remain protected. -/
theorem observed (valid : i < count) (fit : count ≤ 2 ^ 21) (small : bytes.length ≤ 10000)
    (fits : n < 2 ^ 63) : (entry valid fit small n).WitnessFields live n :=
  SequenceWitnessFields.observed valid fit (ordered valid fit small) access fits

variable (ok : Segment.ordered 0 (parts i count n bytes) = true)

include ok

/-- The original script bytes are available through the locking slice. -/
theorem script : ∀ j (hj : j < bytes.length),
    memory i count n bytes (regs i bytes 10 + word j) = bytes[j].toBitVec :=
  SequenceWitnessFields.script ok

end BtcLean.Impl.ISA.RV64.EngineWitness.SequenceWit
