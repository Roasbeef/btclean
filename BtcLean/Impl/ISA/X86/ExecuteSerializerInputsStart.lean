import BtcLean.Impl.ISA.X86.ExecuteCompactDispatch

/-!
  # The initial x86-64 input cursors

  Checked claims:
  * The nil count result leads to the measured table and count saves.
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

/-- Two slots retain the working table and its actual length. -/
def inputsHeader (m : Memory) (sp tx : Word) : Memory :=
  storeLE 8 (storeLE 8 m (sp + 104) (readLE m (tx + 8) 8))
    (sp + 88) (readLE m (tx + 16) 8)

/-- The successful count return skips error handling, reloads the
effective slice and reaches the loop comparison with index zero. -/
theorem serializerInputsStart
    (mapped : Mapped btcdAMD64TxEncodeBodyBase btcdAMD64TxEncodeBody m)
    (ex : UserSpan p.executable btcdAMD64TxEncodeBodyBase btcdAMD64TxEncodeBody.size)
    (read : UserSpan p.readable sp 184)
    (write : UserSpan p.writable sp 184)
    (table : UserSpan p.readable (ptr + 8) 8) (count : UserSpan p.readable (ptr + 16) 8)
    (away : DisjointRead (sp + 104) 8 (ptr + 16) 8)
    (top : r 4 = sp) (ok : r 0 = 0) (tx : readLE m (sp + 128) 8 = ptr) :
    CheckedArrives p ⟨btcdAMD64TxEncodeBodyBase + 325, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64TxEncodeBodyBase + 404 ∧
      t.regs 4 = sp ∧ t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧
      t.regs 2 = ptr ∧ t.regs 11 = readLE m (ptr + 8) 8 ∧
      t.regs 12 = readLE m (ptr + 16) 8 ∧ t.regs 0 = 0 ∧
      t.mem = inputsHeader m sp ptr) := by
  have safe := missesText write ex
  x86_block mapped
  rw [ok, ite_eq_right (by decide)]
  x86_block mapped
  simp only [zeroAdd, top, tx]
  refine ⟨Spend.xSlot read (by decide), table, Spend.xSlot write (by decide), ?_⟩
  have saved := mapped.afterStore 8 (readLE m (ptr + 8) 8) (safe.storeField 104 8 (by decide))
  x86_block saved
  simp only [zeroAdd, top]
  have apart : DisjointRead (sp + 104#64) 8 (ptr + 16) 8 := away
  rw [apart.read_store]
  refine ⟨count, Spend.xSlot write (by decide), ?_⟩
  have done := saved.afterStore 8 (readLE m (ptr + 16) 8) (safe.storeField 88 8 (by decide))
  x86_block done
  exact ⟨by dsimp only; decide, _, .refl, rfl, top, by repeat' constructor⟩

end BtcLean.Impl.ISA.X86.Execute
