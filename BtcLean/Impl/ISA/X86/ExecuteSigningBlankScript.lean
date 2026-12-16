import BtcLean.Impl.ISA.X86.ExecuteSigningBlankAmount

/-!
  # Blanking an output script

  Checked claims:
  * The three header words become zero before the cursor advances.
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

/-- The barrier check follows the vector clear. The nil pointer
store reaches the increment, then the next output test. -/
theorem signingBlankScript
    (mapped : Mapped btcdAMD64CalcSignatureHashBase btcdAMD64CalcSignatureHash m)
    (ex : UserSpan p.executable btcdAMD64CalcSignatureHashBase btcdAMD64CalcSignatureHash.size)
    (lo : r 46 = 0) (hi : r 47 = 0) (write : UserSpan p.writable (r 1) 32)
    (barrier : UserSpan p.readable btcdAMD64Barrier 4)
    (disabled : readLE m btcdAMD64Barrier 4 = 0)
    (clear : DisjointRead (r 1) 32 btcdAMD64Barrier 4) :
    CheckedArrives p ⟨btcdAMD64CalcSignatureHashBase + 790, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64CalcSignatureHashBase + 736 ∧
      t.regs 4 = r 4 ∧ t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.regs 10 = r 10 ∧ t.regs 0 = r 0 + 1 ∧
      t.mem = storeLE 8 (storeLE 8 (storeLE 8 m (r 1 + 16) 0) (r 1 + 24) 0) (r 1 + 8) 0) := by
  have safe := missesText write ex
  x86_block mapped
  simp only [zeroAdd, lo, hi, BitVec.reduceAdd]
  refine ⟨write.field 16 16 (by decide), ?_⟩
  have img := mapped.afterStore 8 0 (safe.storeField 16 8 (by decide))
  have img' := img.afterStore 8 0 (safe.storeField 24 8 (by decide))
  x86_block img'
  refine ⟨barrier, ?_⟩
  erw [(clear.storeField 24 8 (by decide)).read_store,
    (clear.storeField 16 8 (by decide)).read_store, disabled]
  rw [ite_eq_left (by decide)]
  x86_block img'
  simp only [zeroAdd]
  refine ⟨write.field 8 8 (by decide), ?_⟩
  have final := img'.afterStore 8 0 (safe.storeField 8 8 (by decide))
  x86_block final 736
  exact ⟨(ex.2 736 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, rfl, rfl, lo, hi,
    rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Execute
