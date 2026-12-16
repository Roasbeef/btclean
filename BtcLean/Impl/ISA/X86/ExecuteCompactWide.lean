import BtcLean.Impl.ISA.X86.ExecuteCompactTest

/-!
  # The wide CompactSize store

  Checked claims:
  * The actual scratch bound and stores produce the measured 5 bytes.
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

/-- The 5-byte branch writes the exact count into the supplied scratch
slice before loading the writer target. -/
theorem compactWide
    (mapped : Mapped btcdAMD64WriteVarIntBufBase btcdAMD64WriteVarIntBuf m)
    (ex : UserSpan p.executable btcdAMD64WriteVarIntBufBase btcdAMD64WriteVarIntBuf.size)
    (write : UserSpan p.writable (r 6) 8)
    (len : r 8 = 8) (cap : r 9 = 8) (limit : (r 7).toNat < 2 ^ 32) :
    CheckedArrives p ⟨btcdAMD64WriteVarIntBufBase + 154, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64WriteVarIntBufBase + 190 ∧ t.regs = put r 2 4294967295 ∧
      t.mem = storeLE 4 (storeLE 1 m (r 6) 254) (r 6 + 1) (r 7) ∧ t.fsBase = fs) := by
  have first : DisjointRead (r 6) 1 btcdAMD64WriteVarIntBufBase
      btcdAMD64WriteVarIntBuf.size := by
    simpa using (missesText write ex).storeField 0 1 (by decide)
  have le : (r 7).toNat ≤ (4294967295 : Word).toNat := Nat.le_of_lt_succ limit
  x86_block mapped
  erw [ite_eq_right (compactFits le)]
  x86_block mapped
  rw [len]
  erw [ite_eq_right (by decide)]
  x86_block mapped
  simp only [zeroAdd, addZero]
  refine ⟨by simpa using write.field 0 1 (by decide), ?_⟩
  have tag := mapped.afterStore 1 254 first
  x86_block tag
  rw [cap]
  erw [ite_eq_right (by decide)]
  x86_block tag
  simp only [zeroAdd]
  exact ⟨Spend.xSlot write (by decide), by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Execute
