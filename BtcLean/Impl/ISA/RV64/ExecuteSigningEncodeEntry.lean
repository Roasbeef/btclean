import BtcLean.Impl.ISA.RV64.ExecuteSigningEncodeFrame

/-!
  # The checked call through the captured transaction

  Checked claims:
  * The two loads use the unmodified capture from the original caller.
  * The reached encoder sees the earlier writer and the exact method spill.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {sp : Word}

/-- The checked frame saves followed by the protocol-zero call
reach the transaction encoder with the original captured body and
writer. Both link slots and the four-byte method remain readable. -/
theorem enterEncoder
    (mapped : Mapped btcdRV64CalcSignatureHashFuncBase btcdRV64CalcSignatureHashFunc m)
    (ex : TextAccess p btcdRV64CalcSignatureHashFuncBase btcdRV64CalcSignatureHashFunc.size)
    (safe : DisjointRead sp 88 btcdRV64CalcSignatureHashFuncBase btcdRV64CalcSignatureHashFunc.size)
    (write : Span p.writable sp 88) (aligned : sp.toNat % 8 = 0)
    (stack : r 2 = sp + 64) (guard : DataAccess p.readable (r 27 + 16) 8)
    (room : (readLE m (r 27 + 16) 8).toNat < (r 2).toNat)
    (txn : DataAccess p.readable (r 26 + 8) 8) (tag : DataAccess p.readable (r 26 + 16) 4)
    (bodyGap : DisjointRead sp 88 (r 26 + 8) 8) (modeGap : DisjointRead sp 88 (r 26 + 16) 4) :
    CheckedArrives p ⟨btcdRV64CalcSignatureHashFuncBase, r, m⟩ (fun t =>
      t.pc = btcdRV64TxEncodeBase ∧ t.regs 1 = btcdRV64CalcSignatureHashFuncBase + 60 ∧
      t.regs 10 = readLE m (r 26 + 8) 8 ∧ t.regs 11 = r 10 ∧ t.regs 12 = r 11 ∧
      t.regs 13 = 0 ∧ t.regs 14 = 1 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
      Scan.Framed m t.mem sp 88 ∧ readLE t.mem sp 8 = r 1 ∧
      (readLE t.mem (sp + 56) 4).truncate 32 = (readLE m (r 26 + 16) 4).truncate 32 ∧
      readLE t.mem (sp + 64) 8 = readLE m (sp + 64) 8 ∧ readLE t.mem (sp + 72) 8 = r 10 ∧
      readLE t.mem (sp + 80) 8 = r 11) := by
  obtain ⟨y, path, pc, top, gor, table, ptr, closure, heap⟩ :=
    encodeSave mapped ex safe write aligned stack guard room
  have frame : Scan.Framed m y.mem sp 88 := heap.symm ▸ encodeSaved_frame _ _ _ _ _
  obtain ⟨z, run, entry, link, body, tab, obj, version, base, fixed, thread, mem⟩ :=
    encodeCall (frame.mapped safe mapped) ex safe write aligned top
      (by rw [closure]; exact txn) (by rw [closure]; exact tag)
  rw [← pc] at run
  rw [closure, frame _ _ bodyGap] at body
  rw [closure, frame _ _ modeGap, heap] at mem
  refine ⟨z, path.trans run, entry, link, body, tab.trans table, obj.trans ptr, version, base,
    fixed, thread.trans gor, ?_⟩
  rw [mem]
  exact ⟨encodeHeap_frame _ _ _ _ _ _, encodeHeap_fields _ _ _ _ _ _⟩

end BtcLean.Impl.ISA.RV64.Execute
