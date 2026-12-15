import BtcLean.Impl.ISA.X86.ExecuteStripSpill

/-!
  # Clearing the beginning of the x86-64 tokenizer

  Checked claims:
  * Three checked vector stores clear exactly the first 48 bytes.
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

/-- The three initial vector stores within the tokenizer. -/
def stripHeadMem (m : Memory) (sp : Word) : Memory :=
  clearPair (clearPair (clearPair m sp 88) sp 104) sp 120

/-- The first stores set up the receiver pointer and stay
entirely within the linked frame. -/
theorem stripHead
    (mapped : Mapped btcdAMD64RemoveOpcodeRawBase btcdAMD64RemoveOpcodeRaw m)
    (ex : UserSpan p.executable btcdAMD64RemoveOpcodeRawBase btcdAMD64RemoveOpcodeRaw.size)
    (write : UserSpan p.writable sp 240) (top : r 4 = sp + 8)
    (lo : r 46 = 0) (hi : r 47 = 0) :
    CheckedArrives p ⟨btcdAMD64RemoveOpcodeRawBase + 71, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64RemoveOpcodeRawBase + 90 ∧ t.mem = stripHeadMem m sp ∧
      t.regs = put r 2 (sp + 88) ∧ t.fsBase = fs) := by
  have safe := missesText write ex
  x86_block mapped
  simp only [top, zeroAdd, lo, hi, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have m1 := (mapped.afterStore 8 0 (safe.storeField 88 8 (by decide))).afterStore
    8 0 (safe.storeField 96 8 (by decide))
  x86_block m1
  simp only [zeroAdd, lo, hi, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have m2 := (m1.afterStore 8 0 (safe.storeField 104 8 (by decide))).afterStore
    8 0 (safe.storeField 112 8 (by decide))
  x86_block m2
  simp only [zeroAdd, lo, hi, BitVec.reduceAdd]
  exact ⟨Spend.xSlot write (by decide), by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Execute
