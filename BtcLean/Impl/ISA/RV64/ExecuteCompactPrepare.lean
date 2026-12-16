import BtcLean.Impl.ISA.RV64.ExecuteCompactArgument

/-!
  # The bounded RV64 CompactSize writer entry

  Checked claims:
  * The live stack guard and lengths select the actual byte or FD write.
  * The source words and receiver survive all four prologue stores.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {sp : Word}

/-- The guarded frame saves the caller before either marker arm.
Its byte-count test is made on the original measured register. -/
theorem compactPrepare
    (mapped : Mapped btcdRV64WriteVarIntBufBase btcdRV64WriteVarIntBuf m)
    (ex : TextAccess p btcdRV64WriteVarIntBufBase btcdRV64WriteVarIntBuf.size)
    (safe : DisjointRead sp 88 btcdRV64WriteVarIntBufBase btcdRV64WriteVarIntBuf.size)
    (write : Span p.writable sp 88) (aligned : sp.toNat % 8 = 0)
    (top : r 2 = sp + 40) (guard : DataAccess p.readable (r 27 + 16) 8)
    (room : (readLE m (r 27 + 16) 8).toNat < (r 2).toNat)
    (width : (r 13).toNat < 2 ^ 16) (len : r 15 = 8) :
    CheckedArrives p ⟨btcdRV64WriteVarIntBufBase, r, m⟩ (fun t =>
      t.pc = btcdRV64WriteVarIntBufBase + (if (r 13).toNat < 253 then 74 else 120) ∧
      t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
      t.regs 10 = r 10 ∧ t.regs 11 = r 11 ∧ t.regs 13 = r 13 ∧
      t.regs 14 = r 14 ∧ t.regs 16 = r 16 ∧
      t.mem = compactSaved m sp (r 1) (r 10) (r 11) (r 14)) := by
  obtain ⟨a, begin, pc, stack, thread, tag, rcvr, count, ptr, size, cap, mem⟩ :=
    compactStart mapped ex safe write aligned top guard room
  obtain ⟨b, steps, loc, base, g, table, digest, value, dst, _, capacity, same⟩ :=
    compactTest (begin.mapped mapped ex.2) ex (count.symm ▸ width) (size.trans len)
  rw [← pc] at steps
  rw [count] at loc
  exact ⟨b, begin.trans steps, loc, base.trans stack, g.trans thread, table.trans tag,
    digest.trans rcvr, value.trans count, dst.trans ptr, capacity.trans cap, same.trans mem⟩

end BtcLean.Impl.ISA.RV64.Execute
