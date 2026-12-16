import BtcLean.Impl.ISA.X86.ExecuteWireTagMethod

/-!
  # The x86-64 little-endian method entry

  Checked claims:
  * Both saves leave the link untouched and the receiver and length pass the measured tests.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {sp vm fs main ptr len capacity : Word} {d : Nat}

private theorem zeroAdd (x : Word) : 0 + x = x := BitVec.zero_add x

/-- The method stores its caller BP and buffer pointer around the
link before checking that the receiver and the slice length are valid. -/
def putSaved (m : Memory) (sp : Word) (r : Nat → Word) : Memory :=
  storeLE 8 (storeLE 8 m (sp + 0) (r 5)) (sp + 24) (r 3)

/-- The two stores affect only the low 32 bytes of the call area. -/
theorem putSaved_frame (m : Memory) (sp : Word) (r : Nat → Word) :
    Framed m (putSaved m sp r) sp 32 := by
  unfold putSaved
  iterate 2 apply Framed.write (by decide)
  exact fun _ _ _ => rfl

/-- The non-nil receiver and length four reach the checked store
with the original value and buffer address in SI and BX. -/
theorem wireTagPut
    (mapped : Mapped btcdAMD64PutUint32Base btcdAMD64PutUint32 m)
    (ex : UserSpan p.executable btcdAMD64PutUint32Base btcdAMD64PutUint32.size)
    (write : UserSpan p.writable sp 32)
    (top : r 4 = sp + 8) (obj : r 0 = btcdAMD64ZeroBase) (len : r 1 = 4) :
    CheckedArrives p ⟨btcdAMD64PutUint32Base, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64PutUint32Base + 20 ∧ t.regs 4 = sp ∧
      t.regs 5 = sp ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.regs 3 = r 3 ∧ t.regs 6 = r 6 ∧ t.mem = putSaved m sp r) := by
  have safe := missesText write ex
  x86_block mapped
  simp only [top, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have mapped := mapped.afterStore 8 (r 5) (safe.storeField 0 8 (by decide))
  x86_block mapped
  simp only [zeroAdd, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  rw [BitVec.add_zero] at mapped
  have mapped := mapped.afterStore 8 (r 3) (safe.storeField 24 8 (by decide))
  x86_block mapped
  rw [obj, ite_eq_right (by decide)]
  x86_block mapped
  rw [len, ite_eq_right (by decide)]
  exact ⟨by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    by simp [putSaved]⟩

end BtcLean.Impl.ISA.X86.Execute
