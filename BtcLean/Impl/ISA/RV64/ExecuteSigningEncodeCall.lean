import BtcLean.Impl.ISA.RV64.ExecuteSigningEncodeSave

/-!
  # The protocol-zero transaction encoder call

  Checked claims:
  * The callback reads its transaction and four-byte signing method.
  * The call selects base encoding and passes both writer words.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {sp : Word}

/-- The callback stores the measured method and calls the transaction
encoder with the captured body, both writer arguments, protocol version
zero and base encoding. -/
theorem encodeCall
    (mapped : Mapped btcdRV64CalcSignatureHashFuncBase btcdRV64CalcSignatureHashFunc m)
    (ex : TextAccess p btcdRV64CalcSignatureHashFuncBase btcdRV64CalcSignatureHashFunc.size)
    (safe : DisjointRead sp 88 btcdRV64CalcSignatureHashFuncBase btcdRV64CalcSignatureHashFunc.size)
    (write : Span p.writable sp 88) (aligned : sp.toNat % 8 = 0)
    (top : r 2 = sp) (txn : DataAccess p.readable (r 26 + 8) 8)
    (tag : DataAccess p.readable (r 26 + 16) 4) :
    CheckedArrives p ⟨btcdRV64CalcSignatureHashFuncBase + 36, r, m⟩ (fun t =>
      t.pc = btcdRV64TxEncodeBase ∧ t.regs 1 = btcdRV64CalcSignatureHashFuncBase + 60 ∧
      t.regs 10 = readLE m (r 26 + 8) 8 ∧ t.regs 11 = r 10 ∧ t.regs 12 = r 11 ∧
      t.regs 13 = 0 ∧ t.regs 14 = 1 ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧
      t.mem = storeLE 4 m (sp + 56) (readLE m (r 26 + 16) 4)) := by
  rv_block mapped
  rw [top]
  refine ⟨txn, tag, Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  have saved := mapped.afterStore 4 (readLE m (r 26 + 16) 4)
    (safe.storeField 56 4 (by decide))
  rv_block saved
  exact ⟨_, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, top, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.Execute
