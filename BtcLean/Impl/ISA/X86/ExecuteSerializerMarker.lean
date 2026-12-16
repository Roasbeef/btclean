import BtcLean.Impl.ISA.X86.ExecuteSerializerBase

/-!
  # The no-witness marker

  Checked claims:
  * The zero byte reaches the branch that bypasses the
    optional SegWit marker and flag write.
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

/-- The body records its no-witness decision in the local byte.
The zero test jumps to the input count call setup. -/
theorem serializerMarker
    (mapped : Mapped btcdAMD64TxEncodeBodyBase btcdAMD64TxEncodeBody m)
    (ex : UserSpan p.executable btcdAMD64TxEncodeBodyBase btcdAMD64TxEncodeBody.size)
    (write : UserSpan p.writable sp 184)
    (top : r 4 = sp) (none : r 0 = 0) :
    CheckedArrives p ⟨btcdAMD64TxEncodeBodyBase + 195, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64TxEncodeBodyBase + 261 ∧ t.regs = r ∧ t.fsBase = fs ∧
      t.mem = storeLE 1 m (sp + 79) 0) := by
  x86_block mapped
  simp only [zeroAdd, top, none]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have stored := mapped.afterStore 1 0 ((missesText write ex).storeField 79 1 (by decide))
  x86_block stored
  rw [none, ite_eq_left (by decide)]
  exact ⟨by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Execute
