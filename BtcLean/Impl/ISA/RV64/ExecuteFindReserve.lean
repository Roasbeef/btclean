import BtcLean.Impl.ISA.RV64.ExecuteByteJump

/-!
  # Entry to the RV64 signature deletion scan

  The caller passes the original script followed by the complete
  encoded signature. The nonempty pattern branch reserves a fresh
  output buffer as large as the script.

  Checked claims:
  * The checked prologue saves the link and both argument slices.
  * The allocator receives a byte element, zero length and the
    original program's length as capacity.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r q : Nat → Word}
  {sp vm ra g : Word} {s t u v : State}

variable {n : Nat} {bytes : List UInt8}

/-- The link and seven argument spills in their checked order. -/
def findSaved (m : Memory) (sp : Word) (r : Nat → Word) : Memory :=
  let m := storeLE 8 m (sp + 0) (r 1)
  let m := storeLE 8 m (sp + 128) (r 10)
  let m := storeLE 8 m (sp + 152) (r 13)
  let m := storeLE 8 m (sp + 136) (r 11)
  let m := storeLE 8 m (sp + 128) (r 10)
  let m := storeLE 8 m (sp + 160) (r 14)
  let m := storeLE 8 m (sp + 152) (r 13)
  storeLE 8 m (sp + 144) (r 12)

/-- With a nonempty pattern the helper takes the actual allocation
branch after checking its stack guard and saving both inputs. -/
theorem findReserve (mapped : Mapped btcdRV64FindAndDeleteBase btcdRV64FindAndDelete m)
    (ex : TextAccess p btcdRV64FindAndDeleteBase btcdRV64FindAndDelete.size)
    (safe : DisjointRead sp 168 btcdRV64FindAndDeleteBase btcdRV64FindAndDelete.size)
    (write : Span p.writable sp 168) (aligned : sp.toNat % 8 = 0)
    (stack : r 2 = sp + 120) (guard : DataAccess p.readable (r 27 + 16) 8)
    (room : (readLE m (r 27 + 16) 8).toNat < (r 2).toNat) (positive : r 14 ≠ 0) :
    CheckedArrives p ⟨btcdRV64FindAndDeleteBase, r, m⟩ (fun t =>
      t.pc = btcdRV64MakeSliceTrampolineBase ∧ t.regs 1 = btcdRV64FindAndDeleteBase + 84 ∧
      t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 10 = btcdRV64ByteTypeBase ∧
      t.regs 11 = 0 ∧ t.regs 12 = r 11 ∧ t.mem = findSaved m sp r) := by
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
  iterate 2
    rv_block saved
    simp only [BitVec.reduceAdd, store64]
    apply frameStore saved safe write aligned (by decide) (by decide)
    intro saved
  rv_block saved
  rw [ite_eq_right (by simpa using positive)]
  iterate 5
    rv_block saved
    simp only [BitVec.reduceAdd, store64]
    apply frameStore saved safe write aligned (by decide) (by decide)
    intro saved
  rv_block saved
  exact ⟨_, .refl, rfl, rfl, BitVec.add_zero _, rfl, rfl, rfl, rfl, rfl⟩

/-- All writes lie inside the new frame and five incoming argument slots. -/
theorem findSaved_frame : Framed m (findSaved m sp r) sp 168 := by
  unfold findSaved
  iterate 8 apply Framed.write (by decide)
  exact fun _ _ _ => rfl

end BtcLean.Impl.ISA.RV64.Execute
