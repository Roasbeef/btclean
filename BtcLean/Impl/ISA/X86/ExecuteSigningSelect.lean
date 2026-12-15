import BtcLean.Impl.ISA.X86.ExecuteSigningRow

/-!
  # Replacing the selected input script

  Checked claims:
  * The checked stores take the script slice saved across the transaction copy.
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

/-- The header stores update bounds before the pointer. -/
def signingWrite (m : Memory) (dst ptr len cap : Word) : Memory :=
  storeLE 8 (storeLE 8 (storeLE 8 m (dst + 48) len) (dst + 56) cap) (dst + 40) ptr

/-- The selected row takes the saved script pointer, length and capacity
after the barrier read. The next instruction increments the cursor. -/
theorem signingSelect
    (mapped : Mapped btcdAMD64CalcSignatureHashBase btcdAMD64CalcSignatureHash m)
    (ex : UserSpan p.executable btcdAMD64CalcSignatureHashBase btcdAMD64CalcSignatureHash.size)
    (write : UserSpan p.writable (r 1) 96)
    (barrier : UserSpan p.readable btcdAMD64Barrier 4)
    (disabled : readLE m btcdAMD64Barrier 4 = 0)
    (clear : DisjointRead (r 1) 96 btcdAMD64Barrier 4) :
    CheckedArrives p ⟨btcdAMD64CalcSignatureHashBase + 338, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64CalcSignatureHashBase + 297 ∧
      t.regs 4 = r 4 ∧ t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.regs 0 = r 0 ∧ t.regs 2 = r 2 ∧ t.regs 6 = r 6 ∧
      t.regs 8 = r 8 ∧ t.regs 9 = r 9 ∧ t.regs 10 = r 10 ∧
      t.mem = signingWrite m (r 1) (r 8) (r 6) (r 9)) := by
  have safe := missesText write ex
  x86_block mapped
  simp only [zeroAdd]
  refine ⟨write.field 48 8 (by decide), ?_⟩
  have img := mapped.afterStore 8 (r 6) (safe.storeField 48 8 (by decide))
  x86_block img
  simp only [zeroAdd]
  refine ⟨write.field 56 8 (by decide), ?_⟩
  have img' := img.afterStore 8 (r 9) (safe.storeField 56 8 (by decide))
  x86_block img'
  refine ⟨barrier, ?_⟩
  erw [(clear.storeField 56 8 (by decide)).read_store,
    (clear.storeField 48 8 (by decide)).read_store, disabled]
  rw [ite_eq_left (by decide)]
  x86_block img'
  simp only [zeroAdd]
  refine ⟨write.field 40 8 (by decide), ?_⟩
  have endImg := img'.afterStore 8 (r 8) (safe.storeField 40 8 (by decide))
  x86_block endImg
  exact ⟨(ex.2 297 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Execute
