import BtcLean.Impl.ISA.X86.EvalDeletionPublish
import BtcLean.Impl.ISA.X86.OneByte

/-!
  # Reading back the published four-byte result

  The second vector overlaps the first by four bytes but touches
  neither the low eight bytes nor the final count. A match leaves
  exactly four live bytes in the first word.

  Checked claims:
  * Publication preserves every read outside the 32-byte object.
  * The destination records size four and the temporary's live bytes.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Deletion

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m heap : Memory} {f : Flags} {r : Nat → Word}
  {base sp fs data array atByte script guard : Word} {s t : State} {n h : Nat}

/-- Publication changes only the caller's script object. -/
theorem publishedFrame (m : Memory) (sp script : Word) :
    Scan.Framed m (published m sp script) script 32 := by
  unfold published
  iterate 4 apply Scan.Framed.write (by decide)
  intro a n gap
  have low : DisjointRead script 8 a n := by simpa using gap.storeField 0 8 (by decide)
  exact low.read_store _ _

/-- The two last stores stop at byte 28 and preserve the low word. -/
theorem publishedFields (m : Memory) (sp script : Word) :
    readLE (published m sp script) (script + 28) 4 = 4 ∧
    readLE (published m sp script) script 8 = readLE m (sp + 80) 8 := by
  unfold published
  constructor
  · rw [DisjointRead.read_store (DisjointRead.atOffsets script (by decide)),
      DisjointRead.read_store (DisjointRead.atOffsets script (by decide)), ← Next.readFour,
      Btcd.RiscV.readLE_store32]
    rfl
  have away (d : Word) (w : Nat)
      (hi : ∀ i : Fin 8, w ≤ ((0 : Word) + BitVec.ofNat 64 i.val - d).toNat) :
      DisjointRead (script + d) w script 8 := by
    simpa using DisjointRead.atOffsets script hi
  rw [DisjointRead.read_store (away _ _ (by decide)),
    DisjointRead.read_store (away _ _ (by decide)),
    DisjointRead.read_store (away _ _ (by decide)),
    DisjointRead.read_store (away _ _ (by decide)),
    Scan.read_eight]

private theorem lowByte (m : Memory) (a : Word) (i : Nat) (hi : i < 4) :
    ((readLE m a 8) >>> (8 * i)).truncate 8 = m (a + word i) := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  interval_cases i <;> interval_cases j <;> simp [readLE, word]

/-- Every live byte in the published four-byte script is the
corresponding byte in the temporary before publication. -/
theorem publishedBytes (m : Memory) (sp script : Word) (i : Nat) (hi : i < 4) :
    published m sp script (script + word i) = m (sp + 80 + word i) := by
  rw [← lowByte (published m sp script) script i hi, (publishedFields m sp script).2,
    lowByte _ _ _ hi]

end BtcLean.Impl.ISA.X86.Eval.Deletion
