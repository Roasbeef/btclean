import BtcLean.Impl.ISA.X86.EvalCompactSave

/-!
  # The guarded CompactSize return

  Both terminal SHA writes reach the same guard comparison.
  The following two pops precede the return through the caller's link.

  Checked claims:
  * The short and medium exits reach offset 109 without changing the state
    outside the instruction pointer.
  * With a matching guard, the linked RET restores both saved registers
    and the caller stack pointer.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Compact

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {f : Flags} {r : Nat → Word}
  {base sp fs : Word} {s t : State}

/-- Both terminal write responses jump to the common epilogue. -/
theorem jump {off : Word} (code : Mapped base coreAMD64WriteCompactSize m)
    (ex : UserSpan p.executable base coreAMD64WriteCompactSize.size)
    (last : off = 212 ∨ off = 187) :
    CheckedTrace p ⟨base + off, r, f, m, fs⟩ ⟨base + 109, r, f, m, fs⟩ := by
  suffices CheckedArrives p ⟨base + off, r, f, m, fs⟩ (· = ⟨base + 109, r, f, m, fs⟩) by
    obtain ⟨_, _, path, rfl⟩ := this
    exact path
  rcases last with rfl | rfl
  all_goals
    x86_block code
    exact ⟨(ex.2 109 (by decide +kernel)).1, _, .refl, rfl⟩

/-- The actual guard check and two pops reach the return address supplied
by the caller and restore the callee-saved registers. -/
theorem leave (code : Mapped base coreAMD64WriteCompactSize m)
    (ex : UserSpan p.executable base coreAMD64WriteCompactSize.size)
    (top : r 4 = sp) (read : UserSpan p.readable sp 64)
    (tls : UserSpan p.readable (fs + 40) 8)
    (same : readLE m (sp + 24) 8 = readLE m (fs + 40) 8)
    (valid : (readLE m (sp + 56) 8).toNat < 2 ^ 47) :
    Returns p ⟨base + 109, r, f, m, fs⟩ (fun t =>
      t.pc = readLE m (sp + 56) 8 ∧ t.mem = m ∧ t.fsBase = fs ∧ t.regs 4 = sp + 64 ∧
      t.regs 3 = readLE m (sp + 40) 8 ∧ t.regs 5 = readLE m (sp + 48) 8 ∧
      t.regs 12 = r 12 ∧ t.regs 13 = r 13 ∧ t.regs 14 = r 14 ∧ t.regs 15 = r 15) := by
  change RunToRet (some p) _ _
  have fetch : Need (some p)
      (fun p => UserSpan p.executable base coreAMD64WriteCompactSize.size) := Need.some.mpr ex
  x86_block code
  simp only [top, zeroAdd]
  refine ⟨Spend.xSlot read (by decide), tls, ?_⟩
  rw [same, ite_eq_right (by simp)]
  x86_block code
  simp only [top, BitVec.reduceAdd]
  iterate 3 refine ⟨Spend.xSlot read (by decide), ?_⟩
  exact ⟨valid, by repeat' constructor⟩

end BtcLean.Impl.ISA.X86.Eval.Compact
