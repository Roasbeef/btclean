import BtcLean.Impl.ISA.X86.EvalLegacyInputSetup
import BtcLean.Impl.ISA.X86.EvalLegacyIsolatedCount

/-!
  # Starting the x86-64 ANYONECANPAY input loop

  Checked claims:
  * The serializer starts with the original signed offset and a count of one.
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

/-- The isolated input arm retains the original selected slot. -/
theorem isolatedStart {i : Nat} (code : Mapped base coreAMD64SignatureHash m)
    (ex : UserSpan p.executable base coreAMD64SignatureHash.size)
    (top : r 4 = sp) (selected : r 14 = word i) (write : UserSpan p.writable sp 792) :
    CheckedArrives p ⟨base + 283, r, f, m, fs⟩ (fun t =>
      t.pc = base + 324 ∧ t.fsBase = fs ∧ t.mem = loopFrame (storeLE 4 m (sp + 28) 1) sp i ∧
      t.regs 4 = sp ∧ t.regs 15 = r 15 ∧ t.regs 14 = 0 ∧ t.regs 3 = r 3 ∧
      t.regs 13 = r 13) := by
  x86_block code
  simp only [top, zeroAdd, BitVec.reduceAdd]
  have span : UserSpan p.writable (sp + 28) 4 := Spend.xSlot write (by decide)
  refine ⟨span, ?_⟩
  have nextCode := Eval.mapStore (v := 1) code ex span
  x86_block nextCode
  simp only [top, selected, zeroAdd, addZero, inputOffset]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have set := Eval.mapStore (v := word (104 * i)) nextCode ex
    (show UserSpan p.writable (sp + 72) 8 from Spend.xSlot write (by decide))
  x86_block set
  simp only [top, zeroAdd]
  exact ⟨Spend.xSlot write (by decide), (ex.2 324 (by decide +kernel)).1, _, .refl,
    rfl, rfl, rfl, top, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.LegacyHash
