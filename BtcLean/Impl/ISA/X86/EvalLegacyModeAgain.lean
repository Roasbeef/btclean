import BtcLean.Impl.ISA.X86.EvalLegacyInputChoice

/-!
  # The return from a cleared sequence

  The increment follows the checked zero-sequence call.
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
theorem zeroSequenceBack {j n : Nat} (code : Mapped base coreAMD64SignatureHash m)
    (ex : UserSpan p.executable base coreAMD64SignatureHash.size)
    (top : r 4 = sp) (index : r 14 + 1 = word j)
    (header : UserSpan p.readable (r 15) 8)
    (count : (readLE m (sp + 28) 4).truncate 32 = (word n).truncate 32)
    (step : j ≤ n) (bound : n ≤ 2 ^ 15) (read : UserSpan p.readable (sp + 28) 4) :
    CheckedArrives p ⟨base + 830, r, f, m, fs⟩ (fun t =>
      t.pc = (if j < n then base + 640 else base + 960) ∧ t.fsBase = fs ∧ t.mem = m ∧
      (j < n → t.regs 0 = readLE m (r 15) 8) ∧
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
  simp only [lt]
  by_cases active : j < n
  · rw [decide_eq_true active, ite_eq_right (by decide), ite_eq_left active]
    x86_block code
    simp only [zeroAdd, addZero]
    exact ⟨header, (ex.2 640 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, fun _ => rfl,
      top, rfl, rfl, rfl, rfl⟩
  rw [decide_eq_false active, ite_eq_left (by decide), ite_eq_right active]
  exact ⟨(ex.2 960 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl,
    fun lt => (active lt).elim, top, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.LegacyHash
