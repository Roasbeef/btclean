import BtcLean.Impl.ISA.Spend.TxCopyOutputMemory
import BtcLean.Impl.ISA.X86.ExecuteCloneOutputStore
import BtcLean.Impl.ISA.X86.ExecuteCloneOutputPut

/-!
  # The checked four-word output move

  Checked claims:
  * The two bounds checks, original reads and four real stores
    reach the final pointer-table test with the same output index.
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

/-- The executed path through the two bounds and the first barrier
implements the exact four-word memory update. -/
theorem cloneOutputCopy {src dst : Word}
    (mapped : Mapped btcdAMD64ShallowCopyTxBase btcdAMD64ShallowCopyTx m)
    (ex : UserSpan p.executable btcdAMD64ShallowCopyTxBase btcdAMD64ShallowCopyTx.size)
    (active : (r 1).toInt < (r 2).toInt) (fits : (r 1).toNat < (r 7).toNat)
    (slot : UserSpan p.readable (r 6 + 8 * r 1) 8)
    (fromPtr : readLE m (r 6 + 8 * r 1) 8 = src)
    (toPtr : r 0 + (r 1 <<< 5) = dst)
    (read : UserSpan p.readable src 32) (write : UserSpan p.writable dst 32)
    (barrier : UserSpan p.readable btcdAMD64Barrier 4)
    (disabled : readLE m btcdAMD64Barrier 4 = 0)
    (clear : DisjointRead dst 32 btcdAMD64Barrier 4) :
    CheckedArrives p ⟨btcdAMD64ShallowCopyTxBase + 640, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64ShallowCopyTxBase + 742 ∧
      t.regs 4 = r 4 ∧ t.regs 5 = r 5 ∧ t.regs 14 = r 14 ∧ t.fsBase = fs ∧
      t.regs 46 = r 46 ∧ t.regs 47 = r 47 ∧ t.regs 0 = r 0 ∧
      t.regs 2 = r 2 ∧ t.regs 6 = r 6 ∧ t.regs 7 = r 7 ∧
      t.regs 12 = r 1 ∧ t.regs 8 = dst ∧ t.mem = Spend.TxCopy.outputWrites m src dst) := by
  obtain ⟨ok, v, path, pc, sp, bp, g, tls, lo, hi, arr, count, table, len, idx, ptr, mem⟩ :=
    cloneOutputTest (f := f) (fs := fs) mapped ex active fits slot
      (by rw [fromPtr]; simpa using read.field 0 1 (by decide))
  obtain ⟨_, w, load, loc, r4, r5, r14, seg, r46, r47, r0, r2, r6, r7,
      r12, r1, r8, r15, r3, r11, put⟩ :=
    cloneOutputLoad (f := v.flags) (fs := v.fsBase) mapped ex read write (ptr.trans fromPtr)
      (by rw [arr, idx, toPtr])
  rw [← pc, ← mem] at load
  have safe := missesText write ex
  have img : Mapped btcdAMD64ShallowCopyTxBase btcdAMD64ShallowCopyTx w.mem := by
    rw [put]
    have away : DisjointRead dst 8 btcdAMD64ShallowCopyTxBase btcdAMD64ShallowCopyTx.size := by
      simpa using safe.storeField 0 8 (by decide)
    exact mapped.afterStore 8 _ away
  have inactive : readLE w.mem btcdAMD64Barrier 4 = 0 := by
    have gap : DisjointRead dst 8 btcdAMD64Barrier 4 := by
      simpa using clear.storeField 0 8 (by decide)
    rw [put, gap.read_store, disabled]
  obtain ⟨_, t, stores, pos, top, old, gor, fseg, l, h, ax, dx, si, di, cur, address, out⟩ :=
    cloneOutputStore (r := w.regs) (f := w.flags) (fs := w.fsBase) img ex write
      (by rw [r0, r1, arr, idx, toPtr]) barrier inactive clear
  rw [← loc] at stores
  refine ⟨ok, t, path.trans (load.trans stores), pos, top.trans (r4.trans sp),
    old.trans (r5.trans bp), gor.trans (r14.trans g), fseg.trans (seg.trans tls),
    l.trans (r46.trans lo), h.trans (r47.trans hi), ax.trans (r0.trans arr),
    dx.trans (r2.trans count), si.trans (r6.trans table), di.trans (r7.trans len),
    cur.trans (r12.trans idx), address.trans r8, ?_⟩
  rw [out, r15, r3, r11, put]
  rfl

end BtcLean.Impl.ISA.X86.Execute
