import BtcLean.Impl.ISA.X86.ExecuteSerializerInputsCall

/-!
  # The x86-64 input helper frame

  Checked claims:
  * The stack guard and measured spills preserve the actual return word.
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

/-- The input helper saves its frame pointer and live arguments. -/
def inputSaved (m : Memory) (sp : Word) (r : Nat → Word) : Memory :=
  let m := storeLE 8 m (sp + 72) (r 5)
  let m := storeLE 4 m (sp + 104) (r 1)
  let m := storeLE 8 m (sp + 112) (r 6)
  let m := storeLE 8 m (sp + 136) (r 10)
  let m := storeLE 8 m (sp + 96) (r 3)
  let m := storeLE 8 m (sp + 88) (r 0)
  let m := storeLE 8 m (sp + 120) (r 8)
  let m := storeLE 8 m (sp + 128) (r 9)
  m

/-- Every saved word lies within the occupied input stack interval. -/
theorem inputSaved_frame (m : Memory) (sp : Word) (r : Nat → Word) :
    Framed m (inputSaved m sp r) sp 144 := by
  unfold inputSaved
  iterate 8 apply Framed.write (by decide)
  exact fun _ _ _ => rfl

/-- The linked guard allows the 80-byte frame. All argument spills and
the saved BP remain separate from the return word at offset 80. -/
theorem wireInputStart
    (mapped : Mapped btcdAMD64WriteTxInBufBase btcdAMD64WriteTxInBuf m)
    (ex : UserSpan p.executable btcdAMD64WriteTxInBufBase btcdAMD64WriteTxInBuf.size)
    (write : UserSpan p.writable sp 144)
    (guard : UserSpan p.readable (r 14 + 16) 8)
    (room : (readLE m (r 14 + 16) 8).toNat < (sp + 80).toNat)
    (top : r 4 = sp + 80) :
    CheckedArrives p ⟨btcdAMD64WriteTxInBufBase, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64WriteTxInBufBase + 58 ∧
      t.regs = put (put (put r 4 (sp + 72)) 5 (sp + 72)) 4 sp ∧ t.fsBase = fs ∧
      t.mem = inputSaved m sp r) := by
  have safe := missesText write ex
  x86_block mapped
  simp only [zeroAdd, top]
  refine ⟨guard, ?_⟩
  erw [ite_eq_right (above room)]
  x86_block mapped
  simp only [top, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have mapped := mapped.afterStore 8 (r 5) (safe.storeField 72 8 (by decide))
  x86_block mapped
  simp only [zeroAdd, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg,
    BitVec.reduceAdd, BitVec.add_zero]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have mapped := mapped.afterStore 4 (r 1) (safe.storeField 104 4 (by decide))
  x86_block mapped
  simp only [zeroAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have mapped := mapped.afterStore 8 (r 6) (safe.storeField 112 8 (by decide))
  x86_block mapped
  simp only [zeroAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have mapped := mapped.afterStore 8 (r 10) (safe.storeField 136 8 (by decide))
  x86_block mapped
  simp only [zeroAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have mapped := mapped.afterStore 8 (r 3) (safe.storeField 96 8 (by decide))
  x86_block mapped
  simp only [zeroAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have mapped := mapped.afterStore 8 (r 0) (safe.storeField 88 8 (by decide))
  x86_block mapped
  simp only [zeroAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have mapped := mapped.afterStore 8 (r 8) (safe.storeField 120 8 (by decide))
  x86_block mapped
  simp only [zeroAdd]
  exact ⟨Spend.xSlot write (by decide), by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Execute
