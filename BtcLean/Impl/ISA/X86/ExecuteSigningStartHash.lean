import BtcLean.Impl.ISA.X86.ExecuteSigningDriver

/-!
  # The driver stack and closure

  Checked claims:
  * The linked stack test admits the local frame. BP and the actual
    callback argument are saved on opposite sides of the return word.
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

private theorem addZero (x : Word) : x + 0 = x := BitVec.add_zero x

/-- The driver saves the prior frame pointer below the link and the
closure argument above the caller's 32-byte result. -/
def startHashMemory (m : Memory) (sp bp arg : Word) : Memory :=
  storeLE 8 (storeLE 8 m (sp + 104) bp) (sp + 152) arg

/-- The two initial saves preserve the stack guard register,
segment base and the two halves of the zero vector. -/
theorem startHash
    (mapped : Mapped btcdAMD64DoubleHashRawBase btcdAMD64DoubleHashRaw m)
    (ex : UserSpan p.executable btcdAMD64DoubleHashRawBase btcdAMD64DoubleHashRaw.size)
    (write : UserSpan p.writable sp 160)
    (guard : UserSpan p.readable (r 14 + 16) 8)
    (room : (readLE m (r 14 + 16) 8).toNat < (sp + 112).toNat)
    (top : r 4 = sp + 112) :
    CheckedArrives p ⟨btcdAMD64DoubleHashRawBase, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64DoubleHashRawBase + 26 ∧
      t.regs 4 = sp + 8 ∧ t.regs 5 = sp + 104 ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.mem = startHashMemory m sp (r 5) (r 0)) := by
  have safe := missesText write ex
  x86_block mapped
  simp only [top, zeroAdd]
  refine ⟨guard, ?_⟩
  erw [ite_eq_right (above room)]
  x86_block mapped
  simp only [top, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have saved := mapped.afterStore 8 (r 5) (safe.storeField 104 8 (by decide))
  x86_block saved
  simp only [zeroAdd, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  exact ⟨Spend.xSlot write (by decide), by dsimp only; decide, _, .refl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Execute
