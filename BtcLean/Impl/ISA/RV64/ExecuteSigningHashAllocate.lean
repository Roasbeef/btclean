import BtcLean.Impl.ISA.RV64.ExecuteSigningHashFill

/-!
  # The typed digest allocation call

  Checked claims:
  * The actual jump reaches the allocator through its trampoline.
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

/-- The driver passes the 120-byte digest descriptor and links to +94. -/
theorem driverAllocate (mapped : Mapped btcdRV64DoubleHashRawBase btcdRV64DoubleHashRaw m)
    (ex : TextAccess p btcdRV64DoubleHashRawBase btcdRV64DoubleHashRaw.size)
    (jump : Mapped btcdRV64NewObjectTrampolineBase btcdRV64NewObjectTrampoline m)
    (jumpEx : TextAccess p btcdRV64NewObjectTrampolineBase btcdRV64NewObjectTrampoline.size) :
    CheckedArrives p ⟨btcdRV64DoubleHashRawBase + 78, r, m⟩ (fun t =>
      t.pc = btcdRV64NewObjectBase ∧ t.regs 1 = btcdRV64DoubleHashRawBase + 94 ∧
      t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧ t.regs 10 = btcdRV64ShaDigestTypeBase ∧ t.mem = m) := by
  rv_block mapped
  change CheckedArrives p ⟨btcdRV64NewObjectTrampolineBase, _, _⟩ _
  rv_block jump
  exact ⟨_, .refl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.Execute
