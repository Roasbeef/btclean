import BtcLean.Impl.ISA.RV64.ExecuteCloneOutputTest
import BtcLean.Impl.ISA.RV64.ExecuteCloneOutputLoad
import BtcLean.Impl.ISA.RV64.ExecuteCloneOutputStore
import BtcLean.Impl.ISA.Spend.TxCopyOutputMemory

/-!
  # One complete output copy

  Checked claims:
  * The reached four source reads feed all stores in the local 32-byte row.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {sp : Word}

variable {src dst : Word}

/-- The two bounds and the caller's first barrier read allow the four checked
fields to be written to the next row before the pointer is published. -/
theorem cloneOutputCopy (mapped : Mapped btcdRV64ShallowCopyTxBase btcdRV64ShallowCopyTx m)
    (ex : TextAccess p btcdRV64ShallowCopyTxBase btcdRV64ShallowCopyTx.size)
    (active : (r 8).toInt < (r 5).toInt) (fits : (r 8).toNat < (r 7).toNat)
    (slot : DataAccess p.readable (r 6) 8) (fromPtr : readLE m (r 6) 8 = src)
    (toPtr : r 8 <<< 5 + r 10 = dst) (read : Span p.readable src 32)
    (write : Span p.writable dst 32) (a : src.toNat % 8 = 0) (b : dst.toNat % 8 = 0)
    (barrier : DataAccess p.readable btcdRV64Barrier 4)
    (disabled : readLE m btcdRV64Barrier 4 = 0)
    (clear : DisjointRead dst 32 btcdRV64Barrier 4)
    (safe : DisjointRead dst 32 btcdRV64ShallowCopyTxBase btcdRV64ShallowCopyTx.size) :
    CheckedArrives p ⟨btcdRV64ShallowCopyTxBase + 502, r, m⟩ (fun t =>
      t.pc = btcdRV64ShallowCopyTxBase + 582 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧
      t.regs 5 = r 5 ∧ t.regs 6 = r 6 ∧ t.regs 7 = r 7 ∧ t.regs 8 = r 8 ∧
      t.regs 10 = r 10 ∧ t.regs 18 = dst ∧ t.mem = Spend.TxCopy.outputWrites m src dst) := by
  obtain ⟨v, path, pc, sp, g, len, table, cap, idx, fromReg, base, mem⟩ :=
    cloneOutputTest mapped ex active fits slot
      (by rw [fromPtr]; exact ⟨Nat.mod_one _, by simpa using read.field 0 1 (by decide)⟩)
  have target : v.regs 8 <<< 5 + v.regs 10 = dst := by rw [idx, base, toPtr]
  obtain ⟨w, load, loc, rsp, rg, r5, r6, r7, r8, r10, r18, ptr, count, room, stored⟩ :=
    cloneOutputLoad mapped ex read write a b (fromReg.trans fromPtr) target
  rw [← pc, ← mem] at load
  have text : DisjointRead dst 8 btcdRV64ShallowCopyTxBase btcdRV64ShallowCopyTx.size := by
    simpa using safe.storeField 0 8 (by decide)
  have image : Mapped btcdRV64ShallowCopyTxBase btcdRV64ShallowCopyTx w.mem := by
    rw [stored]
    exact mapped.afterStore 8 _ text
  have inactive : readLE w.mem btcdRV64Barrier 4 = 0 := by
    have gap : DisjointRead dst 8 btcdRV64Barrier 4 := by
      simpa using clear.storeField 0 8 (by decide)
    rw [stored, gap.read_store, disabled]
  obtain ⟨t, save, pos, ts, tg, t5, t6, t7, t8, t10, t18, out⟩ :=
    cloneOutputStore (r := w.regs) image ex (by rw [r18]; exact safe)
      (by rw [r18]; exact write) (by rw [r18]; exact b) barrier inactive
      (by rw [r18]; exact clear)
  rw [← loc] at save
  refine ⟨t, path.trans (load.trans save), pos, ts.trans (rsp.trans sp),
    tg.trans (rg.trans g), t5.trans (r5.trans len), t6.trans (r6.trans table),
    t7.trans (r7.trans cap), t8.trans (r8.trans idx), t10.trans (r10.trans base),
    t18.trans r18, ?_⟩
  rw [out, r18, ptr, room, count, stored]
  rfl

end BtcLean.Impl.ISA.RV64.Execute
