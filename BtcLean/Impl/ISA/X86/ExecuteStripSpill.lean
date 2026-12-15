import BtcLean.Impl.ISA.X86.ExecuteStripStart

/-!
  # The separator and program spills

  Checked claims:
  * A nonempty program reaches the tokenizer setup with all three
    slice words and the low separator byte saved.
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

/-- The separator byte and three slice words written above the link. -/
def stripSpills (m : Memory) (sp : Word) (r : Nat → Word) : Memory :=
  let m := storeLE 1 m (sp + 232) (r 7)
  let m := storeLE 8 m (sp + 224) (r 1)
  let m := storeLE 8 m (sp + 216) (r 3)
  storeLE 8 m (sp + 208) (r 0)

/-- The linked test skips the empty return for a nonempty program
and preserves the original program for the unchanged exit. -/
theorem stripSpill
    (mapped : Mapped btcdAMD64RemoveOpcodeRawBase btcdAMD64RemoveOpcodeRaw m)
    (ex : UserSpan p.executable btcdAMD64RemoveOpcodeRawBase btcdAMD64RemoveOpcodeRaw.size)
    (write : UserSpan p.writable sp 240) (top : r 4 = sp + 8) (nonempty : r 3 ≠ 0) :
    CheckedArrives p ⟨btcdAMD64RemoveOpcodeRawBase + 34, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64RemoveOpcodeRawBase + 71 ∧ t.mem = stripSpills m sp r ∧
      t.regs = r ∧ t.fsBase = fs) := by
  have safe := missesText write ex
  x86_block mapped
  rw [ite_eq_right (by simpa using nonempty)]
  x86_block mapped
  simp only [top, zeroAdd, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have m1 := mapped.afterStore 1 (r 7) (safe.storeField 232 1 (by decide))
  x86_block m1
  simp only [top, zeroAdd, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have m2 := m1.afterStore 8 (r 1) (safe.storeField 224 8 (by decide))
  x86_block m2
  simp only [top, zeroAdd, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have m3 := m2.afterStore 8 (r 3) (safe.storeField 216 8 (by decide))
  x86_block m3
  simp only [top, zeroAdd, BitVec.add_assoc, BitVec.reduceAdd]
  exact ⟨Spend.xSlot write (by decide), by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Execute
