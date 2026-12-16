import BtcLean.Impl.ISA.X86.EvalRowWriterData

/-!
  # The empty inline script

  A substituted output carries an inline size of zero.

  Checked claims:
  * The size call supplies zero, and no data pointer is read.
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

open BtcLean.Script.Sighash (isNone isSingle)

/-- The actual inline size prepares a zero CompactSize argument. -/
theorem blankLength (code : Mapped base coreAMD64OutputWriter m)
    (ex : UserSpan p.executable base coreAMD64OutputWriter.size)
    (top : r 4 = sp) (size : readLE m (r 3 + 28) 4 = 0)
    (read : UserSpan p.readable (r 3 + 28) 4)
    (link : UserSpan p.writable (sp - 8) 8) (user : (base + -6437808).toNat < 2 ^ 47) :
    CheckedArrives p ⟨base + 45, r, f, m, fs⟩
      (AtCall m sp fs r (base + -6437808) (base + 66) 0 (r 2)) := by
  x86_block code
  simp (config := { decide := true }) only [zeroAdd, size, ↓reduceIte, put_apply, top]
  refine ⟨read, ?_⟩
  simp only [true_and, BitVec.add_assoc]
  exact ⟨link, user, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The same marker skips both the pointer load and the payload call. -/
theorem blankPayload (code : Mapped base coreAMD64OutputWriter m)
    (ex : UserSpan p.executable base coreAMD64OutputWriter.size)
    (top : r 4 = sp) (size : readLE m (r 3 + 28) 4 = 0)
    (read : UserSpan p.readable (r 3 + 28) 4) :
    CheckedArrives p ⟨base + 66, r, f, m, fs⟩ (fun t =>
      t.pc = base + 78 ∧ t.mem = m ∧ t.fsBase = fs ∧
      t.regs 4 = sp ∧ t.regs 12 = r 12 ∧ t.regs 13 = r 13 ∧
      t.regs 14 = r 14 ∧ t.regs 15 = r 15 ∧ t.regs 3 = r 3 ∧ t.regs 5 = r 5) := by
  x86_block code
  simp (config := { decide := true }) only [zeroAdd, size, ↓reduceIte]
  refine ⟨read, ?_⟩
  x86_block code
  exact ⟨(ex.2 78 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, top,
    rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.RowWriter
