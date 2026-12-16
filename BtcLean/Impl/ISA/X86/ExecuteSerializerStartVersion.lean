import BtcLean.Impl.ISA.X86.ExecuteSerializerBody

/-!
  # The base transaction writer frame

  Checked claims:
  * The stack guard precedes the saved BP and the first
    three writer and scratch spills.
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

/-- The initial writer spills lie above the incoming return word. -/
def versionFrame (m : Memory) (sp bp table obj ptr : Word) : Memory :=
  let m₁ := storeLE 8 m (sp + 112) bp
  let m₂ := storeLE 8 m₁ (sp + 136) table
  storeLE 8 (storeLE 8 m₂ (sp + 144) obj) (sp + 160) ptr

/-- The writer saves BP, the writer interface and the scratch
pointer after testing the incoming stack against the guard. -/
theorem serializerStartVersion
    (mapped : Mapped btcdAMD64TxEncodeBodyBase btcdAMD64TxEncodeBody m)
    (ex : UserSpan p.executable btcdAMD64TxEncodeBodyBase btcdAMD64TxEncodeBody.size)
    (write : UserSpan p.writable sp 184)
    (guard : UserSpan p.readable (r 14 + 16) 8)
    (room : (readLE m (r 14 + 16) 8).toNat < (sp + 120).toNat)
    (top : r 4 = sp + 120) :
    CheckedArrives p ⟨btcdAMD64TxEncodeBodyBase, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64TxEncodeBodyBase + 42 ∧
      t.regs = put (put (put r 4 (sp + 112)) 5 (sp + 112)) 4 sp ∧ t.fsBase = fs ∧
      t.mem = versionFrame m sp (r 5) (r 3) (r 1) (r 8)) := by
  have safe := missesText write ex
  x86_block mapped
  simp only [zeroAdd, top]
  refine ⟨guard, ?_⟩
  erw [ite_eq_right (above room)]
  x86_block mapped
  simp only [top, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have saved := mapped.afterStore 8 (r 5) (safe.storeField 112 8 (by decide))
  x86_block saved
  simp only [zeroAdd, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg,
    BitVec.reduceAdd, BitVec.add_zero]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have table := saved.afterStore 8 (r 3) (safe.storeField 136 8 (by decide))
  x86_block table
  simp only [zeroAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have obj := table.afterStore 8 (r 1) (safe.storeField 144 8 (by decide))
  x86_block obj
  simp only [zeroAdd]
  exact ⟨Spend.xSlot write (by decide), by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Execute
