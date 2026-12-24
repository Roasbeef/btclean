import BtcLean.Impl.ISA.X86.EvalCheckerShape

/-!
  # Equal public-key bounds in the x86-64 signature checker

  Core tests the two key pointers before it reads the first key byte.
  Equal pointers select the block that returns false.

  Checked claims:
  * The branch neither reads the key nor inspects the signature.
  * The guard is stored before the branch.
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

/-- A key vector with two equal pointers reaches the false block with
the stack guard saved and both frame registers unchanged. -/
theorem emptyBounds {m : Memory} {r : Nat → Word} {f : Flags} {fs base sp array : Word}
    (code : Mapped base coreAMD64CheckECDSASignature m)
    (ex : UserSpan p.executable base coreAMD64CheckECDSASignature.size)
    (bp : r 5 = sp + 208) (arg : r 2 = array)
    (vec : UserSpan p.readable array 16)
    (empty : readLE m array 8 = readLE m (array + 8) 8)
    (away : DisjointRead (sp + 152) 8 (array + 8) 8)
    (tls : UserSpan p.readable (fs + 40) 8)
    (write : UserSpan p.writable (sp + 152) 8) :
    CheckedArrives p ⟨base + 27, r, f, m, fs⟩ (fun t =>
      t.pc = base + 91 ∧ t.fsBase = fs ∧
      t.mem = storeLE 8 m (sp + 152) (readLE m (fs + 40) 8) ∧
      t.regs 5 = sp + 208 ∧ t.regs 4 = r 4) := by
  x86_block code
  simp only [bp, arg, addZero, zeroAdd, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨?_, tls, write, ?_⟩
  · simpa using vec.field 0 8 (by decide)
  have guard := code.afterStore 8 (readLE m (fs + 40) 8) (Payload.textAway write ex)
  x86_block guard
  simp only [arg, zeroAdd, away.read_store]
  refine ⟨Spend.xSlot vec (by decide), ?_⟩
  rw [ite_eq_left (by simpa only [BitVec.ofNat_eq_ofNat, beq_iff_eq] using empty)]
  exact ⟨(ex.2 91 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, bp, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.Checker
