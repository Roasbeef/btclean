import BtcLean.Impl.ISA.RV64.EvalHashPublish

/-!
  # RV64 Core clears the SHA-256 context

  The setup writes thirteen words of the interpreter frame. The
  relative call uses the start of that region as its receiver.

  Checked claims:
  * The linked sequence reaches the constructor with a 104-byte
    cleared region, preserving the top slot and loop registers.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Hash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open Payload.Spare (writeWord)
open Tokenizer (word)

set_option maxRecDepth 65536

variable {p : Permissions} {base : Word} {r : Nat → Word} {m : Memory}

/-- The context consists of consecutive words at byte offset
1352 in the interpreter frame. -/
def clearWords (m : Memory) (sp : Word) : Nat → Memory
  | 0 => m
  | n + 1 => store64 (clearWords m sp n) (sp + word (1352 + n * 8)) 0

/-- The checked stores clear thirteen words and the linked call
sets the context pointer and the return address at offset 13000. -/
theorem constructorCall (mapped : Text.Mapped base coreRV64EvalScript m)
    (ex : TextAccess p base coreRV64EvalScript.size)
    (write : Span p.writable (r 2) 1744) (aligned : (r 2).toNat % 8 = 0) :
    CheckedArrives p ⟨base + 12938, r, m⟩ (fun t =>
      t.pc = base + 154294 ∧ t.regs 1 = base + 13000 ∧
      t.regs 10 = r 2 + 1352 ∧ t.regs 8 = r 2 + 1352 ∧
      t.regs 20 = r 20 ∧ Dup.LoopRegs r t.regs ∧
      t.mem = clearWords m (r 2) 13) := by
  iterate 13
    rv_window mapped ex
    refine writeWord ex (Spend.rvSlot write aligned (by decide) (by decide) (by decide)) mapped ?_
    clear mapped
    intro mapped
  rv_window mapped ex
  refine ⟨_, .refl, rfl, rfl, rfl, rfl, rfl, ?_, rfl⟩
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> rfl

end BtcLean.Impl.ISA.RV64.Eval.Hash
