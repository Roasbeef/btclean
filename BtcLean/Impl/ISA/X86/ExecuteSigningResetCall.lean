import BtcLean.Impl.ISA.X86.ExecuteSigningStartBuffer

/-!
  # The linked call to SHA-256 Reset

  Checked claims:
  * The actual receiver is saved and the driver pushes +69.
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

/-- The saved allocation pointer and the Reset continuation
are the only memory changes from the driver's first reload. -/
def resetStack (m : Memory) (sp ptr : Word) : Memory :=
  storeLE 8 (storeLE 8 m (sp + 96) ptr) sp (btcdAMD64DoubleHashRawBase + 69)

/-- The driver saves its digest pointer, then calls the linked
Reset method with that same pointer in AX. -/
theorem enterReset
    (mapped : Mapped btcdAMD64DoubleHashRawBase btcdAMD64DoubleHashRaw m)
    (ex : UserSpan p.executable btcdAMD64DoubleHashRawBase btcdAMD64DoubleHashRaw.size)
    (write : UserSpan p.writable sp 160)
    (top : r 4 = sp + 8) :
    CheckedArrives p ⟨btcdAMD64DoubleHashRawBase + 54, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64ShaResetBase ∧
      t.regs 4 = sp ∧ t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.regs 0 = r 0 ∧
      t.mem = resetStack m sp (r 0)) := by
  have safe := missesText write ex
  x86_block mapped
  simp only [top, zeroAdd, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have saved := mapped.afterStore 8 (r 0) (safe.storeField 96 8 (by decide))
  x86_block saved
  simp only [top, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg,
    BitVec.reduceAdd, BitVec.add_zero]
  exact ⟨by simpa using write.field 0 8 (by decide), by dsimp only; decide, _, .refl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Execute
