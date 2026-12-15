import BtcLean.Impl.ISA.X86.EvalCheckerSave

/-!
  # Reading the two public key vector boundaries

  The implementation loads the beginning before saving the guard,
  then the end after the guard. The intervening store must leave
  that second read intact.

  Checked claims:
  * A nonempty vector reaches +54 with its original begin and end.
  * The guard occupies one measured slot in the local frame.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Checker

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

/-- The first two vector words survive the intervening canary write.
A nonempty range falls through to the load of its first byte. -/
theorem bounds (code : Mapped base coreAMD64CheckECDSASignature m)
    (ex : UserSpan p.executable base coreAMD64CheckECDSASignature.size)
    (bp : r 5 = sp + 208) (arg : r 2 = array)
    (vec : UserSpan p.readable array 16)
    (nonempty : readLE m array 8 ≠ readLE m (array + 8) 8)
    (away : DisjointRead (sp + 152) 8 (array + 8) 8)
    (tls : UserSpan p.readable (fs + 40) 8)
    (write : UserSpan p.writable (sp + 152) 8) :
    CheckedArrives p ⟨base + 27, r, f, m, fs⟩ (fun t =>
      t.pc = base + 54 ∧ t.fsBase = fs ∧
      t.mem = storeLE 8 m (sp + 152) (readLE m (fs + 40) 8) ∧
      t.regs 6 = readLE m array 8 ∧ t.regs 0 = readLE m (array + 8) 8 ∧
      t.regs 5 = sp + 208 ∧ t.regs 4 = r 4 ∧ t.regs 12 = r 12 ∧
      t.regs 7 = r 7 ∧ t.regs 1 = r 1 ∧ t.regs 8 = r 8) := by
  x86_block code
  simp only [bp, arg, addZero, zeroAdd, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨?_, tls, write, ?_⟩
  · simpa using vec.field 0 8 (by decide)
  have guard := code.afterStore 8 (readLE m (fs + 40) 8) (Payload.textAway write ex)
  x86_block guard
  simp only [arg, zeroAdd, away.read_store]
  refine ⟨Spend.xSlot vec (by decide), ?_⟩
  rw [ite_eq_right (by simpa only [BitVec.ofNat_eq_ofNat, beq_iff_eq] using nonempty)]
  exact ⟨(ex.2 54 (by decide +kernel)).1, _, .refl,
    rfl, rfl, rfl, rfl, rfl, bp, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.Checker
