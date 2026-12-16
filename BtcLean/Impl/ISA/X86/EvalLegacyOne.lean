import BtcLean.Impl.ISA.X86.EvalLegacySlots
import BtcLean.Impl.ISA.X86.MovdquRip

/-!
  # The integer one in the pinned x86-64 Core image

  The missing-output handler reads four consecutive words of the
  constant and stores them into the caller's 32-byte result area.
  The proof compares these actual writes with the independent
  signature hash convention.

  Checked claims:
  * The mapped constant has words one, zero, zero and zero.
  * The four stores write exactly the 32 legacy digest bytes and
    preserve every disjoint read.
-/

namespace BtcLean.Impl.ISA.X86.Eval.LegacyHash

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

open BtcLean.Impl.Btcd.RiscV.Text (readText)

/-- The two unaligned vector reads fetch the little-endian integer one. -/
theorem oneWords (mapped : Mapped coreAMD64LegacyOneBase coreAMD64LegacyOne m) :
    readLE m coreAMD64LegacyOneBase 8 = 1 ∧
    readLE m (coreAMD64LegacyOneBase + 8) 8 = 0 ∧
    readLE m (coreAMD64LegacyOneBase + 16) 8 = 0 ∧
    readLE m (coreAMD64LegacyOneBase + 24) 8 = 0 := by
  have eq := readText (by decide) mapped
  exact ⟨(eq 0 8 (by decide)).trans (by decide +kernel),
    (eq 8 8 (by decide)).trans (by decide +kernel),
    (eq 16 8 (by decide)).trans (by decide +kernel),
    (eq 24 8 (by decide)).trans (by decide +kernel)⟩

/-- The four word stores produced by the two result writes. -/
def oneStore (m : Memory) (out : Word) : Memory :=
  let a := storeLE 8 m out 1
  let b := storeLE 8 a (out + 8) 0
  let c := storeLE 8 b (out + 16) 0
  storeLE 8 c (out + 24) 0

/-- Only the thirty-two bytes starting at the result pointer may change. -/
theorem oneStore_frame (m : Memory) (out : Word) :
    Scan.Framed m (oneStore m out) out 32 := by
  unfold oneStore
  iterate 3 apply Scan.Framed.write (by decide)
  intro a n gap
  have safe : DisjointRead out 8 a n := fun j hj => (by decide : 8 ≤ 32).trans (gap j hj)
  exact safe.read_store _ _

/-- Every returned byte is the corresponding byte of the independent
legacy missing-output constant. -/
theorem oneStore_bytes (m : Memory) (out : Word) :
    ∀ i, ∀ hi : i < Script.Sighash.one.bytes.length,
      oneStore m out (out + word i) = Script.Sighash.one.bytes[i].toBitVec := by
  rw [Script.Sighash.one_bytes]
  intro i hi
  simp only [List.length_cons, List.length_replicate] at hi
  simp only [oneStore, storeLE, ← BitVec.sub_sub, BitVec.add_comm out (word i),
    BitVec.add_sub_cancel]
  interval_cases i <;> rfl

end BtcLean.Impl.ISA.X86.Eval.LegacyHash
