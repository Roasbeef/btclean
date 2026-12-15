import BtcLean.Impl.ISA.X86.ExecuteStripTail

/-!
  # Installing the program in the local tokenizer

  Checked claims:
  * The linked frame receives the original three slice words and
    the initial ordinal minus one.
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

/-- The program and ordinal stores in the newly cleared tokenizer. -/
def stripFieldsMem (m : Memory) (sp data size cap : Word) : Memory :=
  let m := storeLE 8 m (sp + 88) data
  let m := storeLE 8 m (sp + 96) size
  let m := storeLE 8 m (sp + 104) cap
  storeLE 4 m (sp + 120) (-1)

/-- The linked stores install the program, capacity and initial ordinal. -/
theorem stripFields
    (mapped : Mapped btcdAMD64RemoveOpcodeRawBase btcdAMD64RemoveOpcodeRaw m)
    (ex : UserSpan p.executable btcdAMD64RemoveOpcodeRawBase btcdAMD64RemoveOpcodeRaw.size)
    (write : UserSpan p.writable sp 240) (top : r 4 = sp + 8) :
    CheckedArrives p ⟨btcdAMD64RemoveOpcodeRawBase + 105, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64RemoveOpcodeRawBase + 128 ∧
      t.mem = stripFieldsMem m sp (r 0) (r 3) (r 1) ∧
      t.regs = r ∧ t.fsBase = fs) := by
  have safe := missesText write ex
  x86_block mapped
  simp only [top, zeroAdd, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have m1 := mapped.afterStore 8 (r 0) (safe.storeField 88 8 (by decide))
  x86_block m1
  simp only [top, zeroAdd, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have m2 := m1.afterStore 8 (r 3) (safe.storeField 96 8 (by decide))
  x86_block m2
  simp only [top, zeroAdd, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have m3 := m2.afterStore 8 (r 1) (safe.storeField 104 8 (by decide))
  x86_block m3
  simp only [top, zeroAdd, BitVec.add_assoc, BitVec.reduceAdd]
  exact ⟨Spend.xSlot write (by decide), by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Execute
