import BtcLean.Impl.ISA.RV64.EvalFirstHandler
import BtcLean.Impl.ISA.RV64.EvalInvalidError
import BtcLean.Impl.ISA.Spend.Invalid

/-!
  # Rejecting an invalid first opcode in the linked RV64 interpreter

  OP_RESERVED is below the count threshold. The other invalid bytes
  cost one operation. Every case reaches the bad opcode branch with
  the original live registers for cleanup.

  Checked claims:
  * The selector sends the six named bytes and all 69 undefined
    bytes to offset 840 at the start of active base Script.
  * The linked interpreter returns false and optionally reports
    status 15, preserving saved registers and the caller frame.
-/

namespace BtcLean.Impl.ISA.RV64.Eval

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {p : Permissions} {r : Nat → Word} {m : Memory}
  {base sp guard canary data stop : Word} {op : UInt8} {tail : List UInt8}

/-- Invalid and VERIF bytes reach the bad opcode branch at the initial count. -/
theorem invalidOffset (bad : Spend.InvalidOrVerIf op) : opcodeOffset op 0 = 840 := by
  have all : ∀ i < 256, i ∈ [80, 98, 101, 102, 137, 138] ∨ 187 ≤ i →
      opcodeOffset (UInt8.ofNat i) 0 = 840 := by decide +kernel
  simpa only [UInt8.ofNat_toNat] using all op.toNat op.toNat_lt bad

/-- Invalid and VERIF bytes report a bad opcode at every active
position where the operation limit allows execution. -/
theorem AtHandler.returns_invalid {pos : Nat} {t : State}
    (h : AtHandler p m r base sp guard canary stop pos 0 op t)
    (bad : Spend.InvalidOrVerIf op) :
    Returns p t (Failed 15 r m sp) := by
  obtain ⟨pc, regs, heap⟩ := t
  obtain ⟨target, ⟨top, gp, tp, _, _, err⟩, _, _, _, _, _, _, frame, saved, exit⟩ := h
  dsimp only at target top gp tp err frame exit
  rw [invalidOffset bad] at target
  subst pc
  obtain ⟨before, after, steps, ret, step, addr, restored, failed, status⟩ :=
    returns_invalidError exit top gp tp err
  exact ⟨before, after, steps, ret, step, addr, restored, failed, _, frame, status⟩

/-- When the first byte is invalid or VERIF, base EvalScript
reports SCRIPT_ERR_BAD_OPCODE and returns false for any suffix. -/
theorem returns_invalid (prog : Program p m base sp guard canary r data stop (op :: tail))
    (size : (op :: tail).length ≤ 10000) (bad : Spend.InvalidOrVerIf op)
    (table : Text.Mapped (base + 1318 + 0x365c6e#64) coreRV64EvalDispatch m)
    (apart : Numeric.SeparateData r sp (base + 1318 + 0x365c6e#64) coreRV64EvalDispatch.size)
    (reader : DisjointRead (sp + -112) 112 (base + 1318 + 0x365c6e#64) coreRV64EvalDispatch.size)
    (read : op.toNat - 79 ≤ 107 → DataAccess p.readable
      (base + 1318 + 0x365c6e#64 + word (4 * (op.toNat - 79))) 4) :
    Returns p ⟨base, r, m⟩ (Failed 15 r m sp) := by
  obtain ⟨t, run, selected⟩ :=
    firstHandler prog size bad.decode.1 bad.decode.2.1 table apart reader read
  have h : AtHandler p m r base sp guard canary stop 0 0 op t := selected
  exact Returns.prepend run (h.returns_invalid bad)

end BtcLean.Impl.ISA.RV64.Eval
