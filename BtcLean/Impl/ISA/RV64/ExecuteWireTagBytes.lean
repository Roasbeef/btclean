import BtcLean.Impl.ISA.RV64.ExecuteWireTagPut

/-!
  # Writing the RV64 signing method bytes

  Checked claims:
  * Each checked byte store uses its selected low lane of the original UInt32 value.
  * The four writes agree with the earlier proved little-endian serialization.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {sp : Word}

private theorem putLow (m : Memory) (a x : Word) (v : BitVec 32) (low : x.truncate 32 = v) :
    storeLE 1 m a x = storeLE 1 m a (v.signExtend 64) := by
  subst v
  funext p
  simp only [storeLE]
  split
  · have zero : (p - a).toNat = 0 := by omega
    rw [zero]
    bv_decide
  rfl

/-- The four actual stores put the method into the granted slice
in the same byte order as the little-endian version word. -/
theorem wireTagBytes {v : BitVec 32}
    (mapped : Mapped btcdRV64PutUint32Base btcdRV64PutUint32 m)
    (ex : TextAccess p btcdRV64PutUint32Base btcdRV64PutUint32.size)
    (safe : DisjointRead (r 11) 4 btcdRV64PutUint32Base btcdRV64PutUint32.size)
    (write : Span p.writable (r 11) 4) (aligned : (r 11).toNat % 8 = 0)
    (value : (r 14).truncate 32 = v) :
    CheckedArrives p ⟨btcdRV64PutUint32Base + 58, r, m⟩ (fun t =>
      t.pc = btcdRV64PutUint32Base + 86 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧
      t.mem = versionBytes m (r 11) v) := by
  rv_block mapped
  rw [putLow _ _ _ _ value]
  have access := Spend.rvSlot (n := 1) (off := 0#64) write aligned
    (by decide) (by decide) (by decide)
  rw [BitVec.add_zero] at access
  have z := safe.storeField 0 1 (by decide)
  rw [BitVec.add_zero] at z
  refine ⟨access, ?_⟩
  have one := mapped.afterStore 1 (v.signExtend 64) z
  rv_block one
  simp only [value, BitVec.reduceAdd]
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  have two := one.afterStore 1 ((v >>> 8).signExtend 64) (safe.storeField 1 1 (by decide))
  rv_block two
  simp only [value, BitVec.reduceAdd]
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  have three := two.afterStore 1 ((v >>> 16).signExtend 64) (safe.storeField 2 1 (by decide))
  rv_block three
  simp only [value, BitVec.reduceAdd]
  exact ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), _, .refl,
    rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.Execute
