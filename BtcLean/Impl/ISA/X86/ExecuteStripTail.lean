import BtcLean.Impl.ISA.X86.ExecuteStripHead

/-!
  # Clearing the end of the x86-64 tokenizer

  Checked claims:
  * Three checked vector stores clear exactly the last 40 bytes.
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

/-- The three final vector stores within the tokenizer. -/
def stripTailMem (m : Memory) (sp : Word) : Memory :=
  clearPair (clearPair (clearPair m sp 136) sp 152) sp 160

/-- The final stores overlap by eight bytes and stay
entirely within the linked frame. -/
theorem stripTail
    (mapped : Mapped btcdAMD64RemoveOpcodeRawBase btcdAMD64RemoveOpcodeRaw m)
    (ex : UserSpan p.executable btcdAMD64RemoveOpcodeRawBase btcdAMD64RemoveOpcodeRaw.size)
    (write : UserSpan p.writable sp 240) (dest : r 2 = sp + 88)
    (lo : r 46 = 0) (hi : r 47 = 0) :
    CheckedArrives p ⟨btcdAMD64RemoveOpcodeRawBase + 90, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64RemoveOpcodeRawBase + 105 ∧ t.mem = stripTailMem m sp ∧
      t.regs = r ∧ t.fsBase = fs) := by
  have safe := missesText write ex
  x86_block mapped
  simp only [dest, zeroAdd, lo, hi, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have m1 := (mapped.afterStore 8 0 (safe.storeField 136 8 (by decide))).afterStore
    8 0 (safe.storeField 144 8 (by decide))
  x86_block m1
  simp only [dest, zeroAdd, lo, hi, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have m2 := (m1.afterStore 8 0 (safe.storeField 152 8 (by decide))).afterStore
    8 0 (safe.storeField 160 8 (by decide))
  x86_block m2
  simp only [dest, zeroAdd, lo, hi, BitVec.add_assoc, BitVec.reduceAdd]
  exact ⟨Spend.xSlot write (by decide), by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Execute
