import BtcLean.Impl.ISA.Initial

/-!
  # Stack copy of a malformed-push error

  Both fork builds construct the same three-word error value before
  converting it to an interface. The field offsets are relative to the
  tokenizer's own stack pointer after the frame allocation.

  Checked claims:
  * The stack copy contains code 27 and the returned description.
  * The three stores preserve all reads outside the 24-byte value.
  * Publishing the interface sets both words and preserves disjoint reads.
-/

namespace BtcLean.Impl.ISA.Tokenizer

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Scan

/-- The concrete type pointer occupies the second word of a Go itab. -/
def errorType (table : Array (BitVec 8)) : Word :=
  readLE (Text.text 0 table) 8 8

/-- The three stores to the local txscript.Error before runtime.convT. -/
def errorValue (m : Memory) (sp ptr len : Word) : Memory :=
  store64 (store64 (store64 m (sp + 80) 27) (sp + 88) ptr) (sp + 96) len

/-- The runtime reads the error code and string header from the three
words starting at the supplied address. -/
def ErrorValueAt (m : Memory) (addr ptr len : Word) : Prop :=
  readLE m addr 8 = 27 ∧ readLE m (addr + 8) 8 = ptr ∧ readLE m (addr + 16) 8 = len

/-- The prepared value contains code 27 and both string words in order. -/
theorem error_fields (m : Memory) (sp ptr len : Word) :
    ErrorValueAt (errorValue m sp ptr len) (sp + 80) ptr len := by
  simp (disch := decide) only [ErrorValueAt, errorValue, store64, BitVec.add_assoc,
    show (80 : Word) + 8 = 88 by decide, show (80 : Word) + 16 = 96 by decide,
    DisjointRead.read_field, read_eight, true_and]

/-- Preparing the value preserves every disjoint read. -/
theorem error_framed (m : Memory) (sp ptr len : Word) :
    Framed m (errorValue m sp ptr len) (sp + 80) 24 := by
  unfold errorValue
  rw [show sp + 96 = sp + 80 + 16 by rw [BitVec.add_assoc]; rfl,
    show sp + 88 = sp + 80 + 8 by rw [BitVec.add_assoc]; rfl]
  iterate 2
    apply Framed.write
    · decide
  intro a n safe
  exact (show DisjointRead (sp + 80) 8 a n from fun i hi =>
    le_trans (by decide : 8 ≤ 24) (safe i hi)).read_store _ _

/-- Both builds publish the itab first and then the boxed value. -/
def setError (m : Memory) (tok tab obj : Word) : Memory :=
  store64 (store64 m (tok + 72) tab) (tok + 80) obj

/-- The tokenizer has a non-nil error interface containing the supplied value. -/
def HasError (m : Memory) (tok tab obj : Word) : Prop :=
  readLE m (tok + 72) 8 = tab ∧ tab ≠ 0 ∧ readLE m (tok + 80) 8 = obj

/-- The data store leaves the nonzero interface table in place. -/
theorem has_error (m : Memory) (tok tab obj : Word) (valid : tab ≠ 0) :
    HasError (setError m tok tab obj) tok tab obj := by
  unfold HasError setError store64
  rw [DisjointRead.read_field _ _ _ _ _ _ _ (by decide), read_eight, read_eight]
  exact ⟨rfl, valid, rfl⟩

/-- Installing the interface leaves disjoint memory intact. -/
theorem setError_framed (m : Memory) (tok tab obj : Word) :
    Framed m (setError m tok tab obj) tok 88 := by
  unfold setError
  iterate 2
    apply Framed.write
    · decide
  exact fun _ _ _ => rfl

end BtcLean.Impl.ISA.Tokenizer
