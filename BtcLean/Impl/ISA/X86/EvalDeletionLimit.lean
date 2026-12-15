import BtcLean.Impl.ISA.X86.EvalDeletionRoom

/-!
  # Checking the available space before comparing the pattern

  The two representations use distinct source registers. The allocated
  form always exceeds the remaining bytes of a 25-byte locking script.

  Checked claims:
  * The allocated path reaches the reader without loading the buffer.
  * The inline path enters comparison only when enough bytes remain.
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

variable {k : Nat}

/-- An allocated pattern has more bytes than any suffix of the
locking script. The checked branch goes directly to the reader. -/
theorem allocatedSkip (code : Mapped base coreAMD64FindAndDelete m)
    (ex : UserSpan p.executable base coreAMD64FindAndDelete.size)
    (count : r 8 = word n) (haveLeft : r 12 = word k)
    (remaining : k ≤ 25) (large : 28 < n) (limit : n ≤ 523) :
    CheckedArrives p ⟨base + 306, r, f, m, fs⟩ (fun t =>
      t.pc = base + 377 ∧ t.fsBase = fs ∧ t.mem = m ∧ t.regs = r) := by
  have short : (word k).toNat < (word n).toNat := by
    simp only [word, BitVec.toNat_ofNat]
    omega
  x86_block code
  simp only [count, haveLeft, decide_eq_true short, ↓reduceIte]
  exact ⟨(ex.2 377 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, rfl⟩

/-- The remaining count and direct size determine whether the
machine sets up a comparison or goes immediately to the reader. -/
theorem directTest (code : Mapped base coreAMD64FindAndDelete m)
    (ex : UserSpan p.executable base coreAMD64FindAndDelete.size)
    (count : r 7 = word n) (haveLeft : r 12 = word k)
    (remaining : k ≤ 25) (short : n ≤ 28) :
    CheckedArrives p ⟨base + 562, r, f, m, fs⟩ (fun t =>
      t.pc = base + (if k < n then 377 else 571) ∧
      t.fsBase = fs ∧ t.mem = m ∧ t.regs = r) := by
  have less : (word k).toNat < (word n).toNat ↔ k < n := by
    simp only [word, BitVec.toNat_ofNat]
    omega
  x86_block code
  simp only [count, haveLeft, decide_eq_true_eq, less]
  refine ⟨?_, _, .refl, ?_, rfl, rfl, rfl⟩
  · split
    · exact (ex.2 377 (by decide +kernel)).1
    exact (ex.2 571 (by decide +kernel)).1
  split <;> rfl

end BtcLean.Impl.ISA.X86.Eval.Deletion
