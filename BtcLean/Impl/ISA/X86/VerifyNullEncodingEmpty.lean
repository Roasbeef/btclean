import BtcLean.Impl.ISA.X86.EvalConsensusGate

/-!
  # The x86-64 signature encoding check accepts an empty range

  The checked vector loads return equal pointers. The helper
  saves its guard and goes straight to the successful epilogue.

  Checked claims:
  * No signature payload is read on the way to the success block.
  * The stack and TLS values are unchanged.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Consensus

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {f : Flags} {r : Nat → Word}
  {base sp fs array : Word}

/-- Equal vector bounds cause the checked branch to enter the
success epilogue without inspecting any signature byte. -/
theorem emptySignatureFlags (code : Mapped base coreAMD64CheckSignatureEncoding m)
    (ex : UserSpan p.executable base coreAMD64CheckSignatureEncoding.size)
    (top : r 4 = sp + 96) (input : r 7 = array)
    (vec : UserSpan p.readable array 16)
    (empty : readLE m array 8 = readLE m (array + 8) 8)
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
  rw [ite_eq_left (by simpa only [BitVec.ofNat_eq_ofNat, beq_iff_eq] using empty)]
  exact ⟨(ex.2 106 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, top⟩

end BtcLean.Impl.ISA.X86.Eval.Consensus
