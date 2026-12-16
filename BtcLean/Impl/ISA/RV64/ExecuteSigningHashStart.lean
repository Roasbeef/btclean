import BtcLean.Impl.ISA.RV64.ExecuteSigningDriver

/-!
  # The RV64 double-hash driver prologue

  Checked claims:
  * The driver saves the checked link and the original closure pointer.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {sp : Word}

/-- The driver saves the link twice at SP and the closure above its result. -/
def driverSaved (m : Memory) (sp link arg : Word) : Memory :=
  storeLE 8 (storeLE 8 m sp link) (sp + 144) arg

/-- The split-stack guard admits a 104-byte frame with the two saves. -/
theorem driverStart (mapped : Mapped btcdRV64DoubleHashRawBase btcdRV64DoubleHashRaw m)
    (ex : TextAccess p btcdRV64DoubleHashRawBase btcdRV64DoubleHashRaw.size)
    (safe : DisjointRead sp 152 btcdRV64DoubleHashRawBase btcdRV64DoubleHashRaw.size)
    (write : Span p.writable sp 152) (aligned : sp.toNat % 8 = 0)
    (stack : r 2 = sp + 104) (guard : DataAccess p.readable (r 27 + 16) 8)
    (room : (readLE m (r 27 + 16) 8).toNat < (r 2).toNat) :
    CheckedArrives p ⟨btcdRV64DoubleHashRawBase, r, m⟩ (fun t =>
      t.pc = btcdRV64DoubleHashRawBase + 40 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
      t.regs 5 = sp + 112 ∧ t.regs 6 = sp + 144 ∧ t.mem = driverSaved m sp (r 1) (r 10)) := by
  rv_block mapped
  refine ⟨guard, ?_⟩
  rw [ite_eq_left (by exact decide_eq_true room)]
  rv_block mapped
  simp only [stack, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  have saved := mapped.afterStore 8 (r 1) (safe.storeField 0 8 (by decide))
  rv_block saved
  simp only [stack, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  rw [store64_twice]
  rv_block saved
  simp only [BitVec.reduceAdd, store64]
  apply frameStore saved safe write aligned (by decide) (by decide)
  intro first
  rv_block first 40
  simp only [BitVec.reduceAdd, BitVec.add_zero]
  exact ⟨_, .refl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.Execute
