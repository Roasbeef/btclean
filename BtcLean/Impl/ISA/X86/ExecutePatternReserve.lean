import BtcLean.Impl.ISA.Spend.SignaturePush
import BtcLean.Impl.ISA.X86.ExecutePatternSelect

/-!
  # The three allocation call sites in pushEncoding

  Checked claims:
  * Each selected site saves the capacity, passes a zero initial
    length and the linked byte descriptor and pushes its own link.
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

/-- The return address selects the matching header writer. -/
def patternLink (n : Nat) : Word :=
  btcdAMD64PushEncodingBase + (if n ≤ 75 then 229 else if n ≤ 255 then 179 else 83)

/-- The allocation argument adds the full signature length to
its one-, two- or three-byte header. -/
def patternCapacity (n : Nat) : Word :=
  word n + (if n ≤ 75 then 1 else if n ≤ 255 then 2 else 3)

/-- The checked code stores the capacity and pushes the link on
each of the three reachable paths to runtime.makeslice. -/
theorem patternReserve {n : Nat}
    (mapped : Mapped btcdAMD64PushEncodingBase btcdAMD64PushEncoding m)
    (ex : UserSpan p.executable btcdAMD64PushEncodingBase btcdAMD64PushEncoding.size)
    (write : UserSpan p.writable sp 120)
    (top : r 4 = sp + 8) (len : r 3 = word n) :
    CheckedArrives p ⟨btcdAMD64PushEncodingBase + patternSite n, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64MakeSliceBase ∧ t.regs 0 = btcdAMD64ByteTypeBase ∧
      t.regs 3 = 0 ∧ t.regs 1 = patternCapacity n ∧
      t.regs 4 = sp ∧ t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧
      t.fsBase = fs ∧ t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.mem = storeLE 8 (storeLE 8 m (sp + 56) (patternCapacity n)) sp (patternLink n)) := by
  have safe := missesText write ex
  unfold patternSite patternLink patternCapacity
  split_ifs
  all_goals
    x86_block mapped
    simp only [top, zeroAdd, len, BitVec.add_assoc, BitVec.reduceAdd]
    refine ⟨Spend.xSlot write (by decide), ?_⟩
  · have next := mapped.afterStore 8 (word n + 1) (safe.storeField 56 8 (by decide))
    x86_block next
    simp only [top, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd,
      BitVec.add_zero]
    exact ⟨by simpa using write.field 0 8 (by decide), by dsimp only; decide, _, .refl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · have next := mapped.afterStore 8 (word n + 2) (safe.storeField 56 8 (by decide))
    x86_block next
    simp only [top, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd,
      BitVec.add_zero]
    exact ⟨by simpa using write.field 0 8 (by decide), by dsimp only; decide, _, .refl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · have next := mapped.afterStore 8 (word n + 3) (safe.storeField 56 8 (by decide))
    x86_block next
    simp only [top, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd,
      BitVec.add_zero]
    exact ⟨by simpa using write.field 0 8 (by decide), by dsimp only; decide, _, .refl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Execute
