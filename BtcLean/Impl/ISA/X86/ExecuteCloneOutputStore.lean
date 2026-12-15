import BtcLean.Impl.ISA.X86.ExecuteCloneOutputLoad

/-!
  # Installing the output script header

  Checked claims:
  * The two bounds are written before the barrier read and pointer
    store. The caller keeps the original cursor in R12.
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

/-- The three stores after the amount use the same destination,
with the inactive barrier letting the saved pointer reach offset eight. -/
theorem cloneOutputStore {dst : Word}
    (mapped : Mapped btcdAMD64ShallowCopyTxBase btcdAMD64ShallowCopyTx m)
    (ex : UserSpan p.executable btcdAMD64ShallowCopyTxBase btcdAMD64ShallowCopyTx.size)
    (write : UserSpan p.writable dst 32) (addr : r 0 + r 1 = dst)
    (barrier : UserSpan p.readable btcdAMD64Barrier 4)
    (disabled : readLE m btcdAMD64Barrier 4 = 0)
    (clear : DisjointRead dst 32 btcdAMD64Barrier 4) :
    CheckedArrives p ⟨btcdAMD64ShallowCopyTxBase + 695, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64ShallowCopyTxBase + 742 ∧
      t.regs 4 = r 4 ∧ t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.regs 0 = r 0 ∧
      t.regs 2 = r 2 ∧ t.regs 6 = r 6 ∧ t.regs 7 = r 7 ∧
      t.regs 12 = r 12 ∧ t.regs 8 = r 8 ∧
      t.mem = storeLE 8 (storeLE 8 (storeLE 8 m (dst + 16) (r 15)) (dst + 24) (r 3))
        (dst + 8) (r 11)) := by
  have safe := missesText write ex
  x86_block mapped
  simp only [zeroAdd, ← BitVec.add_assoc (r 0), addr]
  refine ⟨write.field 16 8 (by decide), ?_⟩
  have img := mapped.afterStore 8 (r 15) (safe.storeField 16 8 (by decide))
  x86_block img
  simp only [zeroAdd, ← BitVec.add_assoc (r 0), addr]
  refine ⟨write.field 24 8 (by decide), ?_⟩
  have img' := img.afterStore 8 (r 3) (safe.storeField 24 8 (by decide))
  x86_block img'
  refine ⟨barrier, ?_⟩
  erw [(clear.storeField 24 8 (by decide)).read_store,
    (clear.storeField 16 8 (by decide)).read_store,
    disabled]
  rw [ite_eq_left (by decide)]
  x86_block img' 737
  simp only [zeroAdd, ← BitVec.add_assoc (r 0), addr]
  exact ⟨write.field 8 8 (by decide), (ex.2 742 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Execute
