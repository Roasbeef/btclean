import BtcLean.Impl.ISA.X86.ExecuteSigningResetWords

/-!
  # The counters and linked Reset return

  Checked claims:
  * The counter store clears a 16-byte pair.
  * The saved +69 link is read by the checked RET.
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

/-- The final vector store clears both digest counters while
retaining the stack pointer, receiver and frame pointer. -/
theorem resetCounters
    (mapped : Mapped btcdAMD64ShaResetBase btcdAMD64ShaReset m)
    (ex : UserSpan p.executable btcdAMD64ShaResetBase btcdAMD64ShaReset.size)
    (write : UserSpan p.writable (r 0) 120)
    (lo : r 46 = 0) (hi : r 47 = 0) :
    CheckedArrives p ⟨btcdAMD64ShaResetBase + 118, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64ShaResetBase + 123 ∧ t.regs = r ∧ t.fsBase = fs ∧
      t.mem = clearPair m (r 0) 96) := by
  x86_block mapped
  simp only [lo, hi, zeroAdd, BitVec.reduceAdd]
  exact ⟨Spend.xSlot write (by decide), by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl⟩

/-- The digest's Reset method returns through the actual stack word,
restoring the driver stack and leaving the object intact. -/
theorem resetReturn
    (mapped : Mapped btcdAMD64ShaResetBase btcdAMD64ShaReset m)
    (ex : UserSpan p.executable btcdAMD64ShaResetBase btcdAMD64ShaReset.size)
    (read : UserSpan p.readable (r 4) 8)
    (ret : readLE m (r 4) 8 = btcdAMD64DoubleHashRawBase + 69) :
    RunToRet (some p) ⟨btcdAMD64ShaResetBase + 123, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64DoubleHashRawBase + 69 ∧ t.regs 4 = r 4 + 8 ∧
      t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.regs 0 = r 0 ∧ t.mem = m) := by
  have access : Need (some p)
      (fun p => UserSpan p.executable btcdAMD64ShaResetBase btcdAMD64ShaReset.size) :=
    Need.some.mpr ex
  x86_block mapped
  exact ⟨read, by rw [ret]; decide, ret⟩

end BtcLean.Impl.ISA.X86.Execute
