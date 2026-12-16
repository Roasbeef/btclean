import BtcLean.Impl.ISA.X86.EvalRowWriterCall
import BtcLean.Impl.ISA.Core.Storage
import BtcLean.Impl.ISA.X86.GetOpPayload

/-!
  # The locking script's actual length

  The checked caller stores locking scripts out of line. The size field
  therefore includes the bias of 29 for every script, even an empty one.

  Checked claims:
  * The comparison on the stored word selects the unbiased length.
  * The CompactSize call uses that length with a return link of +66.
-/

namespace BtcLean.Impl.ISA.X86.Eval.RowWriter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {f : Flags} {r : Nat → Word}
  {base sp fs : Word} {s t : State}

/-- The encoded length fits the low word and compares above the inline
limit, while subtracting the external bias recovers the original length. -/
theorem externalSize {n : Nat} (bound : n ≤ 2 ^ 20) :
    (!(decide ((word (n + 29)).toNat < (28 : Word).toNat) ||
      (word (n + 29) == 28))) = true ∧ word (n + 29) - 29 = word n := by
  have big := (Count.externalZ (n := n) (by omega)).1
  refine ⟨?_, ?_⟩
  · simp only [Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not,
      beq_eq_false_iff_ne]
    exact ⟨not_lt_of_ge big.le, fun h => (ne_of_gt big) (congrArg BitVec.toNat h)⟩
  rw [show word (n + 29) = word n + 29 from BitVec.ofNat_add .., BitVec.add_sub_cancel]

/-- The measured size field supplies the original count in RSI and
the saved receiver in RDI for the linked length write. -/
theorem lengthCall {n : Nat} (code : Mapped base coreAMD64OutputWriter m)
    (ex : UserSpan p.executable base coreAMD64OutputWriter.size)
    (top : r 4 = sp) (size : readLE m (r 3 + 28) 4 = word (n + 29))
    (bound : n ≤ 2 ^ 20) (read : UserSpan p.readable (r 3 + 28) 4)
    (link : UserSpan p.writable (sp - 8) 8) (user : (base + -6437808).toNat < 2 ^ 47) :
    CheckedArrives p ⟨base + 45, r, f, m, fs⟩
      (AtCall m sp fs r (base + -6437808) (base + 66) (word n) (r 2)) := by
  x86_block code
  obtain ⟨big, undo⟩ := externalSize bound
  simp only [zeroAdd, size, GetOp.low (show n + 29 < 2 ^ 32 by omega)]
  refine ⟨read, ?_⟩
  erw [ite_eq_left big]
  rw [BitVec.sub_eq_add_neg] at undo
  simp (config := { decide := true }) only [put_apply, ↓reduceIte, top,
    BitVec.add_assoc, true_and, undo, GetOp.low (show n < 2 ^ 32 by omega)]
  exact ⟨link, user, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.RowWriter
