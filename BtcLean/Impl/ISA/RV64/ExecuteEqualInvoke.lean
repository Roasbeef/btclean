import BtcLean.Impl.ISA.RV64.ExecuteEqualEnter
import BtcLean.Impl.ISA.RV64.ExecuteMemEqual

/-!
  # The RV64 comparison call after the two pops

  Checked claims:
  * A successful first pop stores its length and data pointer
    and calls nipN again on the saved main stack.
  * With both lengths twenty the handler passes the first
    pointer, second pointer and actual length through the
    linker trampoline to runtime.memequal.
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


variable {a b : Word}

/-- The equality handler saves only the first operand's length and pointer. -/
def equalSaved (m : Memory) (sp ptr len : Word) : Memory :=
  storeLE 8 (storeLE 8 m (sp + 80) len) (sp + 104) ptr

/-- The checked nil test leads to a second pop from the same stack.
The first pointer and length remain in the handler's frame. -/
theorem secondNip (mapped : Mapped btcdRV64OpcodeEqualBase btcdRV64OpcodeEqual m)
    (ex : TextAccess p btcdRV64OpcodeEqualBase btcdRV64OpcodeEqual.size)
    (safe : DisjointRead sp 120 btcdRV64OpcodeEqualBase btcdRV64OpcodeEqual.size)
    (write : Span p.writable sp 120) (aligned : sp.toNat % 8 = 0)
    (stack : r 2 = sp) (nil : r 13 = 0)
    (access : DataAccess p.readable (sp + 112) 8) (saved : readLE m (sp + 112) 8 = vm + 288) :
    CheckedArrives p ⟨btcdRV64OpcodeEqualBase + 64, r, m⟩ (fun t =>
      t.pc = btcdRV64NipNBase ∧ t.regs 1 = btcdRV64OpcodeEqualBase + 82 ∧
      t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 10 = vm + 288 ∧ t.regs 11 = 0 ∧
      t.mem = equalSaved m sp (r 10) (r 11)) := by
  rv_block mapped
  rw [nil, ite_eq_right (by decide)]
  rv_block mapped
  rw [stack]
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  have length := mapped.afterStore 8 (r 11) (safe.storeField 80 8 (by decide))
  rv_block length
  rw [stack]
  refine ⟨Spend.rvSlot write aligned (by decide) (by decide) (by decide), ?_⟩
  have first := length.afterStore 8 (r 10) (safe.storeField 104 8 (by decide))
  rv_block first
  rw [stack]
  refine ⟨access, _, .refl, rfl, rfl, stack, rfl, ?_, rfl, rfl⟩
  simp (disch := decide) only [DisjointRead.read_field, saved]
  rfl

/-- The second slice length agrees with the first and the real JAL
and trampoline pass the two pointers to the runtime with link +108. -/
theorem callMemEqual (mapped : Mapped btcdRV64OpcodeEqualBase btcdRV64OpcodeEqual m)
    (ex : TextAccess p btcdRV64OpcodeEqualBase btcdRV64OpcodeEqual.size)
    (jump : Mapped btcdRV64MemEqualTrampolineBase btcdRV64MemEqualTrampoline m)
    (jumpEx : TextAccess p btcdRV64MemEqualTrampolineBase btcdRV64MemEqualTrampoline.size)
    (stack : r 2 = sp) (nil : r 13 = 0) (length : r 11 = 20)
    (read : DataAccess p.readable (sp + 80) 8) (ptr : DataAccess p.readable (sp + 104) 8)
    (saved : readLE m (sp + 80) 8 = 20) (first : readLE m (sp + 104) 8 = a) :
    CheckedArrives p ⟨btcdRV64OpcodeEqualBase + 82, r, m⟩ (fun t =>
      t.pc = btcdRV64MemEqualBase ∧ t.regs 1 = btcdRV64OpcodeEqualBase + 108 ∧
      t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 10 = a ∧ t.regs 11 = r 10 ∧
      t.regs 12 = 20 ∧ t.mem = m) := by
  rv_block mapped
  rw [nil, ite_eq_right (by decide)]
  rv_block mapped
  rw [stack, length, saved]
  refine ⟨read, ?_⟩
  rw [ite_eq_left (by decide)]
  rv_block mapped
  rw [stack, first]
  refine ⟨ptr, ?_⟩
  change CheckedArrives p ⟨btcdRV64MemEqualTrampolineBase, _, _⟩ _
  rv_block jump
  exact ⟨_, .refl, rfl, rfl, stack, rfl, rfl, rfl, rfl, rfl⟩


end BtcLean.Impl.ISA.RV64.Execute
