import BtcLean.Impl.ISA.X86.ExecuteHashInvoke

/-!
  # The x86-64 call from Hash160 to SHA-256

  Checked claims:
  * The checked guard, prologue and two overlapping vector stores
    prepare the 20-byte return area and save the source pointer.
  * The linked CALL gives crypto/sha256.Sum256 the original input
    slice, pushing the continuation at Hash160 +48.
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

/-- The hash caller saves its base, spills the input pointer, clears
the result area and pushes the address after the call to Sum256. -/
def shaStores (m : Memory) (sp bp ptr : Word) : Memory :=
  let saved := storeLE 8 (storeLE 8 m (sp + 280) bp) (sp + 320) ptr
  let lo := storeLE 8 (storeLE 8 saved (sp + 296) 0) (sp + 304) 0
  let hi := storeLE 8 (storeLE 8 lo (sp + 300) 0) (sp + 308) 0
  storeLE 8 hi (sp + 160) (btcdAMD64Hash160Base + 48)

/-- When the saved stack clears the guard, the checked Hash160 prologue
passes all three input words unchanged to crypto/sha256.Sum256. -/
theorem invokeSha (mapped : Mapped btcdAMD64Hash160Base btcdAMD64Hash160 m)
    (ex : UserSpan p.executable btcdAMD64Hash160Base btcdAMD64Hash160.size)
    (write : UserSpan p.writable sp 448)
    (guard : UserSpan p.readable (r 14 + 16) 8)
    (room : (readLE m (r 14 + 16) 8).toNat < (sp + 288).toNat)
    (top : r 4 = sp + 288) (lo : r 46 = 0) (hi : r 47 = 0) :
    CheckedArrives p ⟨btcdAMD64Hash160Base, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64Sha256Base ∧ t.regs 4 = sp + 160 ∧ t.regs 5 = sp + 280 ∧
      t.regs 14 = r 14 ∧ t.fsBase = fs ∧ t.regs 46 = 0 ∧ t.regs 47 = 0 ∧
      t.regs 0 = r 0 ∧ t.regs 3 = r 3 ∧ t.regs 1 = r 1 ∧
      t.mem = shaStores m sp (r 5) (r 0)) := by
  have safe := missesText write ex
  x86_block mapped
  simp only [zeroAdd, top]
  refine ⟨guard, ?_⟩
  erw [ite_eq_right (above room)]
  x86_block mapped
  simp only [top, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have pushed := mapped.afterStore 8 (r 5) (safe.storeField 280 8 (by decide))
  x86_block pushed
  simp only [zeroAdd, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg,
    BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have saved := pushed.afterStore 8 (r 0) (safe.storeField 320 8 (by decide))
  x86_block saved
  simp only [zeroAdd, lo, hi, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have a := saved.afterStore 8 0 (safe.storeField 296 8 (by decide))
  have b := a.afterStore 8 0 (safe.storeField 304 8 (by decide))
  x86_block b
  simp only [zeroAdd, lo, hi, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have c := b.afterStore 8 0 (safe.storeField 300 8 (by decide))
  have d := c.afterStore 8 0 (safe.storeField 308 8 (by decide))
  x86_block d
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_, _, .refl,
    rfl, rfl, rfl, rfl, rfl, lo, hi, rfl, rfl, rfl, rfl⟩
  dsimp only
  decide

end BtcLean.Impl.ISA.X86.Execute
