import BtcLean.Impl.ISA.X86.ExecuteSerializerInputCount

/-!
  # The CompactSize writer frame

  Checked claims:
  * The checked guard precedes the four saves including both interface fields.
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

/-- The count writer argument spills lie above the incoming return word. -/
def compactSaved (m : Memory) (sp bp table obj ptr : Word) : Memory :=
  let m₁ := storeLE 8 m (sp + 32) bp
  let m₂ := storeLE 8 m₁ (sp + 48) table
  storeLE 8 (storeLE 8 m₂ (sp + 56) obj) (sp + 80) ptr

/-- The writer saves BP, the writer interface and the scratch
pointer after testing the incoming stack against the guard. -/
theorem compactStart
    (mapped : Mapped btcdAMD64WriteVarIntBufBase btcdAMD64WriteVarIntBuf m)
    (ex : UserSpan p.executable btcdAMD64WriteVarIntBufBase btcdAMD64WriteVarIntBuf.size)
    (write : UserSpan p.writable sp 88)
    (guard : UserSpan p.readable (r 14 + 16) 8)
    (room : (readLE m (r 14 + 16) 8).toNat < (sp + 40).toNat)
    (top : r 4 = sp + 40) :
    CheckedArrives p ⟨btcdAMD64WriteVarIntBufBase, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64WriteVarIntBufBase + 33 ∧
      t.regs = put (put (put r 4 (sp + 32)) 5 (sp + 32)) 4 sp ∧ t.fsBase = fs ∧
      t.mem = compactSaved m sp (r 5) (r 0) (r 3) (r 6)) := by
  have safe := missesText write ex
  x86_block mapped
  simp only [zeroAdd, top]
  refine ⟨guard, ?_⟩
  erw [ite_eq_right (above room)]
  x86_block mapped
  simp only [top, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have saved := mapped.afterStore 8 (r 5) (safe.storeField 32 8 (by decide))
  x86_block saved
  simp only [zeroAdd, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg,
    BitVec.reduceAdd, BitVec.add_zero]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have table := saved.afterStore 8 (r 0) (safe.storeField 48 8 (by decide))
  x86_block table
  simp only [zeroAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have obj := table.afterStore 8 (r 3) (safe.storeField 56 8 (by decide))
  x86_block obj
  simp only [zeroAdd]
  exact ⟨Spend.xSlot write (by decide), by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Execute
