import BtcLean.Impl.ISA.X86.EvalLegacyInputChoice

/-!
  # The input loop back edge

  The next index and vector count fit in the compared low words.
  The unsigned branch continues exactly below the saved count.

  Checked claims:
  * An active next input returns to the loop head. Equality
    with the count leaves the loop.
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

/-- The linked unsigned comparison goes back to the input loop exactly
when the next index lies below the actual vector count. -/
theorem nextInput {j n : Nat} (code : Mapped base coreAMD64SignatureHash m)
    (ex : UserSpan p.executable base coreAMD64SignatureHash.size)
    (top : r 4 = sp) (index : r 14 = word j)
    (count : (readLE m (sp + 28) 4).truncate 32 = (word n).truncate 32)
    (step : j ≤ n) (bound : n ≤ 2 ^ 15) (read : UserSpan p.readable (sp + 28) 4) :
    CheckedArrives p ⟨base + 947, r, f, m, fs⟩ (fun t =>
      t.pc = (if j < n then base + 324 else base + 960) ∧ t.fsBase = fs ∧ t.mem = m ∧
      t.regs 4 = sp ∧ t.regs 15 = r 15 ∧ t.regs 14 = word j ∧ t.regs 3 = r 3 ∧
      t.regs 13 = r 13) := by
  x86_block code
  simp only [top, index, zeroAdd, count]
  refine ⟨read, ?_⟩
  have lt : (((word j).truncate 32).zeroExtend 64).toNat <
      (((word n).truncate 32).zeroExtend 64 |>.truncate 32 |>.zeroExtend 64).toNat ↔ j < n := by
    simp only [word, BitVec.toNat_ofNat, BitVec.zeroExtend, BitVec.truncate,
      BitVec.toNat_setWidth]
    omega
  simp only [decide_eq_true_eq, lt]
  split_ifs
  · exact ⟨(ex.2 324 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl,
      top, rfl, index, rfl, rfl⟩
  exact ⟨(ex.2 960 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl,
    top, rfl, index, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.LegacyHash
