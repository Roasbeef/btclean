import BtcLean.Impl.ISA.RV64.ExecuteSigningSequenceWrite

/-!
  # One sequence-loop iteration

  Checked claims:
  * The active test skips only the selected input and returns to the same loop head.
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

/-- Both loops increment once. Only a position other than the selected
one writes the four-byte sequence, without changing the table or count. -/
theorem signingSequenceStep (none : Bool)
    (mapped : Mapped btcdRV64CalcSignatureHashBase btcdRV64CalcSignatureHash m)
    (ex : TextAccess p btcdRV64CalcSignatureHashBase btcdRV64CalcSignatureHash.size)
    {row slot : Word} (top : r 2 = sp) (read : Span p.readable sp 296) (aligned : sp.toNat % 8 = 0)
    (fit : (r 6).toNat < (readLE m (sp + 88) 8).toNat)
    (addr : readLE m (sp + 80) 8 + (r 6 <<< 3) = slot)
    (access : DataAccess p.readable slot 8) (active : readLE m slot 8 = row)
    (write : Span p.writable row 96) (align : row.toNat % 8 = 0)
    (safe : DisjointRead row 96 btcdRV64CalcSignatureHashBase btcdRV64CalcSignatureHash.size)
    (lt : (r 6).toInt < (r 5).toInt) :
    CheckedArrives p ⟨btcdRV64CalcSignatureHashBase + (if none then 754 else 702), r, m⟩ (fun t =>
      t.pc = btcdRV64CalcSignatureHashBase + (if none then 754 else 702) ∧
      t.regs 2 = sp ∧ t.regs 5 = r 5 ∧ t.regs 6 = r 6 + 1 ∧
      t.regs 9 = r 9 ∧ t.regs 27 = r 27 ∧
      t.mem = if r 6 = r 9 then m else storeLE 4 m (row + 88) 0) := by
  obtain ⟨a, test, pc, regs, mem⟩ := signingSequenceChoose none mapped ex lt
  by_cases same : r 6 = r 9
  · rw [ite_eq_left same] at pc
    obtain ⟨b, step, loc, sp1, count, next, idx, g, endMem⟩ :=
      signingSequenceInc (r := r) none mapped ex
    rw [← pc, ← regs, ← mem] at step
    rw [ite_eq_left same]
    exact ⟨b, test.trans step, loc, sp1.trans top, count, next, idx, g, endMem⟩
  rw [ite_eq_right same] at pc
  obtain ⟨b, store, loc, sp1, count, old, idx, g, mb⟩ :=
    signingSequenceWrite none mapped ex top read aligned fit addr access active write align safe
  rw [← pc, ← regs, ← mem] at store
  have img := mapped.afterStore 4 0 (safe.storeField 88 4 (by decide))
  obtain ⟨c, step, finish, sp2, len, inc, pick, thread, endMem⟩ :=
    signingSequenceInc (r := b.regs) none img ex
  erw [← loc, ← mb] at step
  rw [ite_eq_right same]
  refine ⟨c, test.trans (store.trans step), finish, sp2.trans sp1, len.trans count, ?_,
    pick.trans idx, thread.trans g, endMem⟩
  rw [inc, old]

end BtcLean.Impl.ISA.RV64.Execute
