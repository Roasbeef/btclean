import BtcLean.Impl.ISA.RV64.EngineSuccess
import BtcLean.Impl.ISA.RV64.FetchPrevOutNone

/-!
  # RV64 NewEngine with a witness program

  After copying the transaction the constructor tests for a witness program.
  When there is one and the caller supplied a hash cache, it looks up the spent
  output, stores the answer in the engine and returns.

  Checked claims:
  * The test leads to the linked lookup with the caller's fetcher.
  * The answer goes to three words of the engine, and the constructor returns
    the engine pointer with a nil error.
-/

namespace BtcLean.Impl.ISA.RV64.NewEngine

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {sp vm ra itab obj : Word}

/-- The constructor calls the output lookup for a witness program when the
caller supplied a hash cache. The transaction and the index stay in place. -/
theorem callFetch (mapped : Mapped btcdRV64NewEngineBase btcdRV64NewEngine m)
    (ex : TextAccess p btcdRV64NewEngineBase btcdRV64NewEngine.size)
    (engine : Span p.readable vm 440) (lined : vm.toNat % 8 = 0)
    (read : Span p.readable sp 296) (aligned : sp.toNat % 8 = 0)
    (stack : r 2 = sp) (ptr : r 5 = vm) (program : readLE m (vm + 392) 8 ≠ 0)
    (cache : readLE m (sp + 264) 8 ≠ 0) (table : readLE m (sp + 280) 8 = itab)
    (data : readLE m (sp + 288) 8 = obj) :
    CheckedArrives p ⟨btcdRV64NewEngineBase + 1550, r, m⟩ (fun s =>
      s.pc = btcdRV64FetchInputPrevOutBase ∧ s.regs 1 = btcdRV64NewEngineBase + 1642 ∧
      s.regs 2 = sp ∧ s.regs 27 = r 27 ∧ s.regs 12 = itab ∧ s.regs 13 = obj ∧ s.mem = m ∧
      s.regs 10 = r 10 ∧ s.regs 11 = r 11) := by
  rv_block mapped
  simp only [ptr, ite_eq_right (beq_eq_false_iff_ne.mpr program ▸ Bool.false_ne_true)]
  refine ⟨Spend.rvSlot engine lined (by decide) (by decide) (by decide), ?_⟩
  rv_block mapped
  rw [stack, ite_eq_left (bne_iff_ne.mpr cache)]
  refine ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide), ?_⟩
  rv_block mapped
  rw [stack, table, data]
  iterate 2 refine ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide), ?_⟩
  exact ⟨_, .refl, rfl, rfl, stack, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The engine after the answer. The table of spent outputs is at `q`. -/
def withOutputs (m : Memory) (vm q len cap : Word) : Memory :=
  storeLE 8 (storeLE 8 (storeLE 8 m (vm + 112) len) (vm + 120) cap) (vm + 104) q

/-- The engine after the nil answer. -/
abbrev withoutOutputs (m : Memory) (vm : Word) : Memory := withOutputs m vm 0 0 0

/-- The answer goes to the engine and the constructor returns. -/
theorem leaveFetch {q len cap : Word} (mapped : Mapped btcdRV64NewEngineBase btcdRV64NewEngine m)
    (ex : TextAccess p btcdRV64NewEngineBase btcdRV64NewEngine.size)
    (safe : DisjointRead vm 440 btcdRV64NewEngineBase btcdRV64NewEngine.size)
    (engine : Span p.writable vm 440) (lined : vm.toNat % 8 = 0)
    (read : Span p.readable sp 296) (aligned : sp.toNat % 8 = 0)
    (stack : r 2 = sp) (slot : readLE m (sp + 192) 8 = vm)
    (link : readLE m sp 8 = ra) (even : ra &&& ~~~1 = ra) (apart : DisjointRead vm 440 sp 8)
    (flag : DataAccess p.readable btcdRV64Barrier 4) (off : readLE m btcdRV64Barrier 4 = 0)
    (away : DisjointRead vm 440 btcdRV64Barrier 4)
    (answer : r 10 = q ∧ r 11 = len ∧ r 12 = cap) :
    RunToRet (some p) ⟨btcdRV64NewEngineBase + 1642, r, m⟩ (fun t =>
      t.pc = ra ∧ t.regs 2 = sp + 200 ∧ t.regs 27 = r 27 ∧ t.mem = withOutputs m vm q len cap ∧
      t.regs 10 = vm ∧ t.regs 11 = 0 ∧ t.regs 12 = 0) := by
  have ex₁ : Need (some p) (fun p => TextAccess p btcdRV64NewEngineBase
      btcdRV64NewEngine.size) := Need.some.mpr ex
  have start : Framed m m vm 440 := fun _ _ _ => rfl
  have field {off : Word} (fits : off.toNat + 8 ≤ 440) (even : off.toNat % 8 = 0) :
      DataAccess p.writable (vm + off) 8 := Spend.rvSlot engine lined fits (by decide) even
  rv_block mapped
  obtain ⟨first, second, third⟩ := answer
  simp only [stack, slot, second, store64]
  refine ⟨Spend.rvSlot read aligned (by decide) (by decide) (by decide),
    field (by decide) (by decide), ?_⟩
  have one := start.write (off := 112) (v := len) (width := 8) (by decide)
  have code := one.mapped safe mapped
  rv_block code
  simp only [third, store64]
  refine ⟨field (by decide) (by decide), ?_⟩
  have two := one.write (off := 120) (v := cap) (width := 8) (by decide)
  have code := two.mapped safe mapped
  rv_block code
  have place : btcdRV64NewEngineBase + (1652#64 + (8204288 + -164)) = btcdRV64Barrier := rfl
  rw [place, two _ _ away, off, ite_eq_left (by decide)]
  refine ⟨flag, ?_⟩
  rv_block code
  simp only [first, store64]
  refine ⟨field (by decide) (by decide), ?_⟩
  have three := two.write (off := 104) (v := q) (width := 8) (by decide)
  have code := three.mapped safe mapped
  rv_block code
  rv_block code
  rw [stack, (three _ _ apart : _ = readLE m sp 8), link]
  exact ⟨⟨aligned, by simpa using read.field 0 8 (by decide)⟩, even, by simp [withOutputs]⟩

end BtcLean.Impl.ISA.RV64.NewEngine
