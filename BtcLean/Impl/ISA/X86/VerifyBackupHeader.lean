import BtcLean.Impl.ISA.X86.VerifyCopyByte

/-!
  # The header of an arbitrary bounded saved payload

  The length argument from the source controls the one-past pointer.
  Both copied cursors initially name the start of the allocation.

  Checked claims:
  * Only the three destination words change.
  * The empty header carries the complete allocated capacity.
-/

namespace BtcLean.Impl.ISA.X86.Verify

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE store64 DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.SpendImages
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {r : Nat → Word} {m : Memory} {f : Flags}
  {base sp fs buf dst ptr : Word} {n : Nat}

/-- Write the capacity pointer and the two identical words in XMM0. -/
def backupHeader (m : Memory) (dst ptr : Word) (n : Nat) : Memory :=
  storeLE 8 (storeLE 8 (storeLE 8 m (dst + 16#64) (ptr + word n)) dst ptr) (dst + 8#64) ptr

/-- The first three writes affect only the newly allocated vector. -/
theorem backupHeader_frame (m : Memory) (dst ptr : Word) (n : Nat) :
    Framed m (backupHeader m dst ptr n) dst 24 := by
  unfold backupHeader
  rw [show storeLE 8 (storeLE 8 m (dst + 16#64) (ptr + word n)) dst ptr =
    storeLE 8 (storeLE 8 m (dst + 16#64) (ptr + word n)) (dst + 0#64) ptr by rw [BitVec.add_zero]]
  iterate 3 apply Framed.write (by decide)
  exact fun _ _ _ => rfl

/-- Both cursors equal the base while the capacity fits the allocation. -/
theorem backupHeader_fields (m : Memory) (dst ptr : Word) (n : Nat) :
    Output.Header (backupHeader m dst ptr n) dst ptr ptr (ptr + word n) := by
  unfold backupHeader Output.Header
  rw [show storeLE 8 (storeLE 8 m (dst + 16#64) (ptr + word n)) dst ptr =
    storeLE 8 (storeLE 8 m (dst + 16#64) (ptr + word n)) (dst + 0#64) ptr by rw [BitVec.add_zero]]
  refine ⟨?_, Scan.read_eight .., ?_⟩
  · conv_lhs => arg 2; rw [← BitVec.add_zero dst]
    simp (disch := decide) only [DisjointRead.read_field, Scan.read_eight]
  · simp (disch := decide) only [DisjointRead.read_field]
    exact Scan.read_eight ..

end BtcLean.Impl.ISA.X86.Verify
