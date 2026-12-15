import BtcLean.Impl.ISA.X86.ExecuteSigningSelect

/-!
  # Clearing the other script headers

  Checked claims:
  * The vector and pointer writes produce exactly a nil slice.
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

/-- The other rows receive a nil slice from XMM15 and the immediate zero store. -/
theorem signingOmit
    (mapped : Mapped btcdAMD64CalcSignatureHashBase btcdAMD64CalcSignatureHash m)
    (ex : UserSpan p.executable btcdAMD64CalcSignatureHashBase btcdAMD64CalcSignatureHash.size)
    (lo : r 46 = 0) (hi : r 47 = 0) (write : UserSpan p.writable (r 1) 96)
    (barrier : UserSpan p.readable btcdAMD64Barrier 4)
    (disabled : readLE m btcdAMD64Barrier 4 = 0)
    (clear : DisjointRead (r 1) 96 btcdAMD64Barrier 4) :
    CheckedArrives p ⟨btcdAMD64CalcSignatureHashBase + 402, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64CalcSignatureHashBase + 297 ∧
      t.regs 4 = r 4 ∧ t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.regs 0 = r 0 ∧ t.regs 2 = r 2 ∧ t.regs 6 = r 6 ∧
      t.regs 8 = r 8 ∧ t.regs 9 = r 9 ∧ t.regs 10 = r 10 ∧
      t.mem = signingWrite m (r 1) 0 0 0) := by
  have safe := missesText write ex
  x86_block mapped
  simp only [zeroAdd, lo, hi, BitVec.reduceAdd]
  refine ⟨write.field 48 16 (by decide), ?_⟩
  have img := mapped.afterStore 8 0 (safe.storeField 48 8 (by decide))
  have img' := img.afterStore 8 0 (safe.storeField 56 8 (by decide))
  x86_block img'
  refine ⟨barrier, ?_⟩
  erw [(clear.storeField 56 8 (by decide)).read_store,
    (clear.storeField 48 8 (by decide)).read_store, disabled]
  rw [ite_eq_left (by decide)]
  x86_block img'
  simp only [zeroAdd]
  refine ⟨write.field 40 8 (by decide), ?_⟩
  have endImg := img'.afterStore 8 0 (safe.storeField 40 8 (by decide))
  x86_block endImg
  exact ⟨(ex.2 297 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, rfl, rfl, lo,
    hi, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Execute
