import BtcLean.Impl.ISA.X86.EvalEncodingSave

/-!
  # The nonempty signature path with flags clear

  The inputs are the live signature vector and the verification
  flags. The first branch observes the actual pair of pointers,
  then the caller's flags disable the three policy tests.

  Checked claims:
  * The saved TLS guard occupies the word below the earlier saves.
  * Unequal pointers and zero flags reach the success block at +106.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Encoding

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

/-- The measured signature bounds are distinct. With flags off, all
three mask branches skip the encoding and hash-type checks. -/
theorem signatureFlags (code : Mapped base coreAMD64CheckSignatureEncoding m)
    (ex : UserSpan p.executable base coreAMD64CheckSignatureEncoding.size)
    (top : r 4 = sp + 96) (input : r 7 = array) (clear : r 6 = 0)
    (vec : UserSpan p.readable array 16)
    (nonempty : readLE m array 8 ≠ readLE m (array + 8) 8)
    (tls : UserSpan p.readable (fs + 40) 8)
    (write : UserSpan p.writable (sp + 120) 8) :
    CheckedArrives p ⟨base + 18, r, f, m, fs⟩ (fun t =>
      t.pc = base + 106 ∧ t.fsBase = fs ∧
      t.mem = storeLE 8 m (sp + 120) (readLE m (fs + 40) 8) ∧ t.regs 4 = sp + 96) := by
  x86_block code
  simp only [top, input, addZero, zeroAdd, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.xSlot vec (by decide), ?_, tls, write, ?_⟩
  · simpa using vec.field 0 8 (by decide)
  have guard := code.afterStore 8 (readLE m (fs + 40) 8) (Payload.textAway write ex)
  x86_block guard
  rw [ite_eq_right (by simpa only [BitVec.ofNat_eq_ofNat, beq_iff_eq] using nonempty)]
  x86_block guard
  rw [clear, ite_eq_right (by decide)]
  x86_block guard
  rw [clear, ite_eq_right (by decide)]
  x86_block guard
  exact ⟨(ex.2 106 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, top⟩

end BtcLean.Impl.ISA.X86.Eval.Encoding
