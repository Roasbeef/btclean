import BtcLean.Impl.ISA.RV64.ExecuteEqualInvoke

/-!
  # The result slice in the RV64 equality opcode

  Checked claims:
  * A mismatch selects a nil slice without calling an allocator.
  * A match calls runtime.newobject for the linked one-byte
    type and the client stores one into the returned address.
-/
namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word}
  {sp ra vm g : Word} {s t : State}


/-- The unequal branch clears both the slice pointer and length. -/
theorem unequalNil (mapped : Mapped btcdRV64OpcodeEqualBase btcdRV64OpcodeEqual m)
    (ex : TextAccess p btcdRV64OpcodeEqualBase btcdRV64OpcodeEqual.size) (no : r 10 = 0) :
    CheckedArrives p ⟨btcdRV64OpcodeEqualBase + 108, r, m⟩ (fun t =>
      t.pc = btcdRV64OpcodeEqualBase + 144 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧
      t.regs 10 = 0 ∧ t.regs 5 = 0 ∧ t.mem = m) := by
  rv_block mapped
  rw [no, ite_eq_right (by decide)]
  rv_block mapped
  exact ⟨_, .refl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A true comparison issues the linked call for the one-byte array. -/
theorem equalObject (mapped : Mapped btcdRV64OpcodeEqualBase btcdRV64OpcodeEqual m)
    (ex : TextAccess p btcdRV64OpcodeEqualBase btcdRV64OpcodeEqual.size)
    (jump : Mapped btcdRV64NewObjectTrampolineBase btcdRV64NewObjectTrampoline m)
    (jumpEx : TextAccess p btcdRV64NewObjectTrampolineBase btcdRV64NewObjectTrampoline.size)
    (yes : r 10 = 1) :
    CheckedArrives p ⟨btcdRV64OpcodeEqualBase + 108, r, m⟩ (fun t =>
      t.pc = btcdRV64NewObjectBase ∧ t.regs 1 = btcdRV64OpcodeEqualBase + 136 ∧
      t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧ t.regs 10 = btcdRV64TrueTypeBase ∧ t.mem = m) := by
  rv_block mapped
  rw [yes, ite_eq_left (by decide)]
  rv_block mapped
  change CheckedArrives p ⟨btcdRV64NewObjectTrampolineBase, _, _⟩ _
  rv_block jump
  exact ⟨_, .refl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The resumed match branch stores the true byte at the actual
allocator result and prepares a one-byte slice. -/
theorem equalByte (mapped : Mapped btcdRV64OpcodeEqualBase btcdRV64OpcodeEqual m)
    (ex : TextAccess p btcdRV64OpcodeEqualBase btcdRV64OpcodeEqual.size)
    (safe : DisjointRead (r 10) 1 btcdRV64OpcodeEqualBase btcdRV64OpcodeEqual.size)
    (write : DataAccess p.writable (r 10) 1) :
    CheckedArrives p ⟨btcdRV64OpcodeEqualBase + 136, r, m⟩ (fun t =>
      t.pc = btcdRV64OpcodeEqualBase + 144 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧
      t.regs 10 = r 10 ∧ t.regs 5 = 1 ∧ t.mem = storeLE 1 m (r 10) 1) := by
  rv_block mapped
  refine ⟨write, ?_⟩
  have next := mapped.afterStore 1 1 safe
  rv_block next 144
  exact ⟨_, .refl, rfl, rfl, rfl, rfl, rfl, rfl⟩


end BtcLean.Impl.ISA.RV64.Execute
