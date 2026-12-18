import BtcLean.Impl.ISA.X86.EvalConsensusMask
import BtcLean.Impl.ISA.X86.EvalEncodingFlags

/-!
  # Selection of the strict signature check

  Every consensus flag except DERSIG is outside the three relevant masks.
  The strict path forwards the two pointers loaded before the guard save.

  Checked claims:
  * The measured nonempty vector supplies the selected branch at +152 or +106.
  * The strict call passes the saved range and pushes the +163 return.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Consensus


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
  {flags : Script.Flags}

/-- The measured signature bounds are distinct. The DERSIG bit
selects the strict test or sends the signature to ordinary success. -/
theorem signatureFlags (code : Mapped base coreAMD64CheckSignatureEncoding m)
    (ex : UserSpan p.executable base coreAMD64CheckSignatureEncoding.size)
    (top : r 4 = sp + 96) (input : r 7 = array) (clear : r 6 = argument flags)
    (vec : UserSpan p.readable array 16)
    (nonempty : readLE m array 8 ≠ readLE m (array + 8) 8)
    (tls : UserSpan p.readable (fs + 40) 8)
    (write : UserSpan p.writable (sp + 120) 8) :
    CheckedArrives p ⟨base + 18, r, f, m, fs⟩ (fun t =>
      t.pc = base + (if flags.derSig then 152 else 106) ∧ t.fsBase = fs ∧
      t.mem = storeLE 8 m (sp + 120) (readLE m (fs + 40) 8) ∧ t.regs 4 = sp + 96 ∧
      (flags.derSig = true → t.regs 5 = argument flags ∧ t.regs 12 = r 2 ∧
        t.regs 13 = readLE m (array + 8) 8 ∧ t.regs 14 = readLE m array 8)) := by
  x86_block code
  simp only [top, input, addZero, zeroAdd, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.xSlot vec (by decide), ?_, tls, write, ?_⟩
  · simpa using vec.field 0 8 (by decide)
  have guard := code.afterStore 8 (readLE m (fs + 40) 8) (Payload.textAway write ex)
  x86_block guard
  rw [ite_eq_right (by simpa only [BitVec.ofNat_eq_ofNat, beq_iff_eq] using nonempty)]
  x86_block guard
  rw [clear, (masks flags).2.2.2.2.2]
  cases enabled : flags.derSig
  · rw [ite_eq_right (by decide)]
    x86_block guard
    rw [clear, (masks flags).2.2.2.2.1, ite_eq_right (by decide)]
    x86_block guard
    rw [move, hashType, ite_eq_left (by decide)]
    exact ⟨(ex.2 106 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, top, by simp⟩
  rw [ite_eq_left (by decide)]
  refine ⟨(ex.2 152 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, top, ?_⟩
  simp only [move]
  exact fun _ => ⟨rfl, rfl, rfl, rfl⟩

/-- The measured bounds of the signature vector are forwarded to
the strict predicate, including the final method byte. -/
theorem strictCall (code : Mapped coreAMD64CheckSignatureEncodingBase
      coreAMD64CheckSignatureEncoding m)
    (ex : UserSpan p.executable coreAMD64CheckSignatureEncodingBase
      coreAMD64CheckSignatureEncoding.size)
    (top : r 4 = sp + 96) (write : UserSpan p.writable (sp + 88) 8) :
    CheckedArrives p ⟨coreAMD64CheckSignatureEncodingBase + 152, r, f, m, fs⟩ (fun t =>
      t.pc = coreAMD64IsValidSignatureEncodingBase ∧ t.fsBase = fs ∧
      t.mem = storeLE 8 m (sp + 88) (coreAMD64CheckSignatureEncodingBase + 163) ∧
      t.regs 4 = sp + 88 ∧ t.regs 7 = r 14 ∧ t.regs 6 = r 13 ∧ t.regs 5 = r 5 ∧
      t.regs 12 = r 12) := by
  x86_block code
  simp only [top, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  exact ⟨write, by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.Consensus
