import BtcLean.Impl.ISA.X86.ExecuteSigningAnyoneBounds

/-!
  # Writing the selected input slice

  Checked claims:
  * The three stores replace the pointer, length and capacity.
  * All other working transaction fields retain their values.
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

/-- The three writes replace the input slice only. -/
def signingOne (m : Memory) (sp addr cap : Word) : Memory :=
  storeLE 8 (storeLE 8 (storeLE 8 m (sp + 80) addr) (sp + 88) 1) (sp + 96) cap

/-- The pointer from BX, length one and capacity from DX are
written to the three words of the input header. -/
theorem signingAnyoneStore
    (mapped : Mapped btcdAMD64CalcSignatureHashBase btcdAMD64CalcSignatureHash m)
    (ex : UserSpan p.executable btcdAMD64CalcSignatureHashBase btcdAMD64CalcSignatureHash.size)
    (top : r 4 = sp + 8) (write : UserSpan p.writable sp 304) :
    CheckedArrives p ⟨btcdAMD64CalcSignatureHashBase + 574, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64CalcSignatureHashBase + 593 ∧
      t.regs 4 = r 4 ∧ t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.regs 10 = r 10 ∧ t.mem = signingOne m sp (r 3) (r 2)) := by
  have safe := missesText write ex
  x86_block mapped
  simp only [top, zeroAdd, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have one := mapped.afterStore 8 (r 3) (safe.storeField 80 8 (by decide))
  x86_block one
  simp only [top, zeroAdd, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have two := one.afterStore 8 1 (safe.storeField 88 8 (by decide))
  x86_block two
  simp only [top, zeroAdd, BitVec.add_assoc, BitVec.reduceAdd]
  exact ⟨Spend.xSlot write (by decide), (ex.2 593 (by decide +kernel)).1, _, .refl,
    rfl, top, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The written span fits exactly the 24-byte working input header. -/
theorem signingOne_frame {addr cap : Word} :
    Framed m (signingOne m sp addr cap) (sp + 80) 24 := by
  intro x k gap
  have a := gap.storeField 0 8 (by decide)
  have b := gap.storeField 8 8 (by decide)
  have c := gap.storeField 16 8 (by decide)
  simp only [BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero] at a b c
  erw [signingOne, c.read_store, b.read_store, a.read_store]

end BtcLean.Impl.ISA.X86.Execute
