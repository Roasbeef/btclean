import BtcLean.Impl.ISA.X86.ExecuteCompactDispatch

/-!
  # The signed output comparison

  Checked claims:
  * The reached index determines whether the output writer is called.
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

/-- The actual signed comparison exits at exhaustion and otherwise
selects the cursor save before reading the table slot. -/
theorem serializerOutputsTest
    (mapped : Mapped btcdAMD64TxEncodeBodyBase btcdAMD64TxEncodeBody m)
    (ex : UserSpan p.executable btcdAMD64TxEncodeBodyBase btcdAMD64TxEncodeBody.size) :
    CheckedArrives p ⟨btcdAMD64TxEncodeBodyBase + 611, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64TxEncodeBodyBase + (if (r 0).toInt < (r 12).toInt then 616 else 690) ∧
      t.regs = r ∧ t.fsBase = fs ∧ t.mem = m) := by
  x86_block mapped
  by_cases h : (r 0).toInt < (r 12).toInt
  · rw [ite_eq_right (by simpa using h), ite_eq_left h]
    exact ⟨by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl⟩
  rw [ite_eq_left (by simpa using h), ite_eq_right h]
  exact ⟨by dsimp only; decide, _, .refl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Execute
