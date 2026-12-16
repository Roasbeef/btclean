import BtcLean.Impl.ISA.X86.EvalPubKeyShortEnds

/-!
  # The outer words of the second x86-64 DER field

  The measured significant length selects two full word loads. The
  first store starts at the right-aligned destination and the last
  ends exactly at the slot boundary.

  Checked claims:
  * Each word uses its original source address and a writable slot.
-/

namespace BtcLean.Impl.ISA.X86.Eval.PubKey

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {f : Flags} {r : Nat → Word}
  {base sp fs data : Word} {off n : Nat}

/-- A significant field of eight through 32 bytes reaches the alignment
step after writing its measured outer words. -/
theorem wideSecond (code : Mapped base coreAMD64ParseDerLax m)
    (ex : UserSpan p.executable base coreAMD64ParseDerLax.size)
    (src : r 5 = data) (read : UserSpan p.readable (data + word off) n)
    (start : r 7 = word off) (count : r 6 = word n)
    (dst : r 13 = sp) (write : UserSpan p.writable (sp + 32) 32)
    (lo : 8 ≤ n) (hi : n ≤ 32) :
    CheckedArrives p ⟨base + 800, r, f, m, fs⟩ (fun t =>
      t.pc = base + 962 ∧ t.mem = outerWords m (data + word off) (sp + 32) n ∧ t.fsBase = fs ∧
      t.regs 0 = word n ∧ t.regs 1 = r 1 ∧ t.regs 2 = sp + 32 + word (32 - n) ∧
      t.regs 4 = r 4 ∧ t.regs 5 = data ∧ t.regs 6 = word n ∧ t.regs 7 = data + word off ∧
      t.regs 12 = r 12 ∧ t.regs 13 = sp ∧ t.regs 14 = r 14 ∧ t.regs 15 = r 15) := by
  have fetch : Need (some p)
      (fun p => UserSpan p.executable base coreAMD64ParseDerLax.size) := Need.some.mpr ex
  have dest : sp - word n + 64 = sp + 32 + word (32 - n) := by
    rw [← shortDest _ hi, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg,
      BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc,
      ← BitVec.add_assoc 32 (-word n), BitVec.add_comm 32 (-word n),
      BitVec.add_assoc (-word n)]
    rfl
  x86_block code
  simp only [start, count, src, dst, BitVec.reduceAdd, zeroAdd]
  rw [ite_eq_left (by simp [word]; omega)]
  x86_block code
  simp only [BitVec.reduceAdd, zeroAdd, addZero, BitVec.add_comm (word off) data,
    dest]
  have safe := Payload.textAway write ex
  have low := write.field (32 - n) 8 (by omega)
  refine ⟨by simpa using read.field 0 8 (by omega), low, ?_⟩
  have a := code.afterStore 8 (readLE m (data + word off) 8)
    (safe.storeField (32 - n) 8 (by omega))
  x86_block a
  simp only [zeroAdd, count, BitVec.reduceAdd, shortLow hi, shortTail lo]
  have last : word (32 - n) + word (n - 8) = 24 := by
    rw [word, word, ← BitVec.ofNat_add, show 32 - n + (n - 8) = 24 by omega]
    rfl
  simp only [last, ← BitVec.add_assoc]
  exact ⟨read.field (n - 8) 8 (by omega), write.field 24 8 (by decide),
    (ex.2 962 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, src, count, rfl, rfl, dst, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.PubKey
