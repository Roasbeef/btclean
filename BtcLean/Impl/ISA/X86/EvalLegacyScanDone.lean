import BtcLean.Impl.ISA.X86.EvalLegacyScanRegs

/-!
  # The terminating reader result

  At the empty suffix the two caller sites branch to different
  joins. Only the counting pass needs to restore the receiver.

  Checked claims:
  * The first pass returns zero separators and restores RBX and R13.
    The second reaches the final span test.
-/

namespace BtcLean.Impl.ISA.X86.Eval.LegacyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {f : Flags} {r : Nat → Word}
  {base sp fs : Word} {s t : State}

variable {ptr tx ctx idx : Word} {n : Nat} {counting : Bool}

/-- A zero reader result ends either scan and restores the script and
receiver. The counting result is the zero separator count in EDX. -/
theorem endScan (code : Mapped base coreAMD64SignatureHash m)
    (ex : UserSpan p.executable base coreAMD64SignatureHash.size)
    (regs : ScanRegs r sp ptr tx ctx idx counting) (noMore : r 0 = 0)
    (writer : counting = true → readLE m (sp + 56) 8 = ctx)
    (read : UserSpan p.readable (sp + 56) 8) :
    CheckedArrives p ⟨base + scanLink counting, r, f, m, fs⟩ (fun t =>
      t.pc = base + scanDone counting ∧ t.fsBase = fs ∧ t.mem = m ∧
      ScanRegs t.regs sp ptr tx ctx idx false ∧ (counting = true → t.regs 2 = 0)) := by
  have test : ((((0 : Word).truncate 8).signExtend 64 |>.truncate 32 |>.zeroExtend 64) == 0) =
      true := by decide
  cases counting
  · simp only [scanLink, Bool.false_eq_true, ↓reduceIte]
    x86_block code
    simp only [noMore, test, ↓reduceIte, false_implies, and_true]
    exact ⟨(ex.2 856 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, regs⟩
  obtain ⟨top, dst, it, pos, arg, bx, obj⟩ := regs
  change r 3 = 0 at bx
  change r 13 = ptr at obj
  simp only [scanLink, ↓reduceIte]
  x86_block code
  simp only [noMore, test, ↓reduceIte, Bool.false_eq_true, Bool.not_true, true_implies]
  x86_block code 531
  simp only [top, bx, obj, zeroAdd, writer rfl]
  exact ⟨read, (ex.2 531 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl,
    ⟨top, dst, it, pos, arg, rfl, rfl⟩, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.LegacyHash
