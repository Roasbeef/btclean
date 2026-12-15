import BtcLean.Impl.ISA.X86.ExecuteStripExit

/-!
  # Saving the filtered program before the transaction copy

  Checked claims:
  * The signing code saves the slice header, reloads the transaction
    and calls the linked shallowCopyTx method with a +148 return.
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

/-- The return from separator removal is saved in three stack words. -/
def cloneSpills (m : Memory) (sp : Word) (r : Nat → Word) : Memory :=
  let m := storeLE 8 m (sp + 136) (r 0)
  let m := storeLE 8 m (sp + 64) (r 3)
  storeLE 8 m (sp + 56) (r 1)

/-- The linked CALL supplies the transaction pointer saved before the
mode test. It pushes the actual continuation below the slice words. -/
theorem cloneCall
    (mapped : Mapped btcdAMD64CalcSignatureHashBase btcdAMD64CalcSignatureHash m)
    (ex : UserSpan p.executable btcdAMD64CalcSignatureHashBase btcdAMD64CalcSignatureHash.size)
    (write : UserSpan p.writable sp 144) (read : UserSpan p.readable (sp + 288) 8)
    (top : r 4 = sp + 8) :
    CheckedArrives p ⟨btcdAMD64CalcSignatureHashBase + 117, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64ShallowCopyTxBase ∧ t.regs 4 = sp ∧ t.regs 5 = r 5 ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.regs 0 = readLE (cloneSpills m sp r) (sp + 288) 8 ∧
      t.mem = storeLE 8 (cloneSpills m sp r) sp (btcdAMD64CalcSignatureHashBase + 148)) := by
  have safe := missesText write ex
  x86_block mapped
  simp only [top, zeroAdd, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have m0 := mapped.afterStore 8 (r 0) (safe.storeField 136 8 (by decide))
  x86_block m0
  simp only [top, zeroAdd, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have m1 := m0.afterStore 8 (r 3) (safe.storeField 64 8 (by decide))
  x86_block m1
  simp only [top, zeroAdd, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have m2 := m1.afterStore 8 (r 1) (safe.storeField 56 8 (by decide))
  x86_block m2
  simp only [top, zeroAdd, BitVec.sub_eq_add_neg, BitVec.add_assoc,
    BitVec.reduceNeg, BitVec.reduceAdd, BitVec.add_zero]
  exact ⟨read, by simpa using write.field 0 8 (by decide), by dsimp only; decide, _, .refl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Execute
