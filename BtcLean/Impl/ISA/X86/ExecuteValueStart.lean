import BtcLean.Impl.ISA.X86.ExecuteBasePath

/-!
  # The x86-64 signature length test

  Checked claims:
  * The stack guard permits the linked byte parser's frame.
  * Nonempty signatures pass the compiler's final-byte bounds test.
    The checked path saves both pointers and the original BP.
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

/-- The byte parser first saves BP and the two input pointers. -/
def valueSaved (m : Memory) (sp : Word) (r : Nat → Word) : Memory :=
  storeLE 8 (storeLE 8 (storeLE 8 m (sp + 128) (r 5)) (sp + 144) (r 0)) (sp + 168) (r 7)

/-- The last byte of a nonempty signature is a valid offset. -/
theorem lastOffset (n : Word) (positive : 0 < n.toNat) :
    (n + (-1)).toNat < n.toNat := by
  rw [← BitVec.sub_eq_add_neg, BitVec.toNat_sub_of_le (by exact positive)]
  change n.toNat - 1 < n.toNat
  omega

/-- The linked guard and bounds check reach the second set of spills.
The byte offset in RDX is one less than the actual slice length. -/
theorem valueStart
    (mapped : Mapped btcdAMD64ParseBaseSigAndPubkeyBase btcdAMD64ParseBaseSigAndPubkey m)
    (ex : UserSpan p.executable btcdAMD64ParseBaseSigAndPubkeyBase
      btcdAMD64ParseBaseSigAndPubkey.size)
    (write : UserSpan p.writable sp 200)
    (guard : UserSpan p.readable (r 14 + 16) 8)
    (room : (readLE m (r 14 + 16) 8).toNat < (sp + 136).toNat)
    (top : r 4 = sp + 136) (positive : 0 < (r 6).toNat) :
    CheckedArrives p ⟨btcdAMD64ParseBaseSigAndPubkeyBase, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64ParseBaseSigAndPubkeyBase + 41 ∧ t.regs 4 = sp + 56 ∧
      t.regs 5 = sp + 128 ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.regs 9 = r 9 ∧
      t.regs 0 = r 0 ∧ t.regs 3 = r 3 ∧ t.regs 1 = r 1 ∧
      t.regs 7 = r 7 ∧ t.regs 6 = r 6 ∧ t.regs 8 = r 8 ∧
      t.regs 2 = r 6 + (-1) ∧ t.mem = valueSaved m sp r) := by
  have safe := missesText write ex
  x86_block mapped
  simp only [zeroAdd, top]
  refine ⟨guard, ?_⟩
  erw [ite_eq_right (above room)]
  x86_block mapped
  simp only [top, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have a := mapped.afterStore 8 (r 5) (safe.storeField 128 8 (by decide))
  x86_block a
  simp only [zeroAdd, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have b := a.afterStore 8 (r 0) (safe.storeField 144 8 (by decide))
  x86_block b
  simp only [zeroAdd, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have c := b.afterStore 8 (r 7) (safe.storeField 168 8 (by decide))
  x86_block c
  simp only [zeroAdd]
  erw [ite_eq_right (above (lastOffset _ positive))]
  exact ⟨by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Execute
