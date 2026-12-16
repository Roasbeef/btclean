import BtcLean.Impl.ISA.RV64.ExecuteSerializerVersionArgs

/-!
  # The four bytes of the RV64 version write

  Checked claims:
  * The signed word load supplies the original low 32 bits.
  * Three logical shifts and four byte stores preserve the argument registers.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {sp : Word}

/-- The version uses four separate byte stores at the scratch pointer. -/
def versionBytes (m : Memory) (ptr : Word) (v : BitVec 32) : Memory :=
  let m := storeLE 1 m ptr (v.signExtend 64)
  let m := storeLE 1 m (ptr + 1) ((v >>> 8).signExtend 64)
  let m := storeLE 1 m (ptr + 2) ((v >>> 16).signExtend 64)
  storeLE 1 m (ptr + 3) ((v >>> 24).signExtend 64)

/-- All other memory survives the version transfer. -/
theorem versionBytes_frame (ptr : Word) (v : BitVec 32) :
    Scan.Framed m (versionBytes m ptr v) ptr 4 := by
  unfold versionBytes
  iterate 3 apply Scan.Framed.write (by decide)
  intro a n gap
  exact DisjointRead.read_store (fun i hi => Nat.le_trans (by decide) (gap i hi)) _ _

/-- The body writes the original version in little-endian order
and rejoins at the writer's method lookup. -/
theorem serializerVersionBytes {v : BitVec 32}
    (mapped : Mapped btcdRV64TxEncodeBodyBase btcdRV64TxEncodeBody m)
    (ex : TextAccess p btcdRV64TxEncodeBodyBase btcdRV64TxEncodeBody.size)
    (safe : DisjointRead (r 15) 4 btcdRV64TxEncodeBodyBase btcdRV64TxEncodeBody.size)
    (write : Span p.writable (r 15) 4) (aligned : (r 15).toNat % 8 = 0)
    (read : DataAccess p.readable (r 10) 4) (version : (readLE m (r 10) 4).truncate 32 = v) :
    CheckedArrives p ⟨btcdRV64TxEncodeBodyBase + 88, r, m⟩ (fun t =>
      t.pc = btcdRV64TxEncodeBodyBase + 120 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧
      t.regs 11 = r 11 ∧ t.regs 12 = r 12 ∧ t.regs 15 = r 15 ∧ t.regs 17 = r 17 ∧
      t.mem = versionBytes m (r 15) v) := by
  rv_block mapped
  simp only [BitVec.reduceAdd, version]
  refine ⟨read, ?_⟩
  have access := Spend.rvSlot (n := 1) (off := 0#64) write aligned
    (by decide) (by decide) (by decide)
  rw [BitVec.add_zero] at access
  have z := safe.storeField 0 1 (by decide)
  rw [BitVec.add_zero] at z
  have narrow : (v.signExtend 64).truncate 32 = v := by bv_decide
  rw [narrow]
  refine ⟨access, ?_⟩
  have one := mapped.afterStore 1 (v.signExtend 64) z
  rv_block one
  simp only [BitVec.reduceAdd]
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  have two := one.afterStore 1 ((v >>> 8).signExtend 64) (safe.storeField 1 1 (by decide))
  rv_block two
  simp only [BitVec.reduceAdd]
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  have three := two.afterStore 1 ((v >>> 16).signExtend 64) (safe.storeField 2 1 (by decide))
  rv_block three
  simp only [BitVec.reduceAdd]
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  exact ⟨_, .refl, by repeat' constructor⟩

end BtcLean.Impl.ISA.RV64.Execute
