import BtcLean.Impl.ISA.RV64.EvalHandlerReport
import BtcLean.Impl.ISA.RV64.EvalDirectError

/-!
  # Immediate base interpreter errors on RV64

  Checked claims:
  * A script beginning with OP_RETURN or OP_CHECKSIGADD fails
    for every suffix within the script size limit.
  * The linked interpreter returns with the status for that opcode.
-/

namespace BtcLean.Impl.ISA.RV64.Eval

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {p : Permissions} {r : Nat → Word} {m : Memory}
  {base sp guard canary data stop : Word} {op : UInt8} {tail : List UInt8}

/-- Both immediate base errors use the shared return path at
any position with room to charge the current operation. -/
theorem AtHandler.returns_direct {pos code : Nat} {t : State}
    (h : AtHandler p m r base sp guard canary stop pos 0 op t)
    (bad : (op = 106 ∧ code = 3) ∨ (op = 186 ∧ code = 15)) :
    Returns p t (Failed (word code) r m sp) := by
  have ⟨_, _, _, _, ver, _⟩ := h
  apply h.returns_report
  intro mapped access align alt last out ex
  rcases bad with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [show opcodeOffset 106 0 = 5164 by decide +kernel]
    exact opReturn mapped access align alt last out ver ex
  rw [show opcodeOffset 186 0 = 2572 by decide +kernel]
  exact checkSigAdd mapped access align alt last out ver ex

/-- Both unconditional first-byte failures in base Script return
false and preserve the original caller and optional status code. -/
theorem returns_direct {code : Nat}
    (prog : Program p m base sp guard canary r data stop (op :: tail))
    (size : (op :: tail).length ≤ 10000)
    (bad : (op = 106 ∧ code = 3) ∨ (op = 186 ∧ code = 15))
    (table : Text.Mapped (base + 1318 + 0x365c6e#64) coreRV64EvalDispatch m)
    (apart : Numeric.SeparateData r sp (base + 1318 + 0x365c6e#64) coreRV64EvalDispatch.size)
    (reader : DisjointRead (sp + -112) 112 (base + 1318 + 0x365c6e#64) coreRV64EvalDispatch.size)
    (read : op.toNat - 79 ≤ 107 → DataAccess p.readable
      (base + 1318 + 0x365c6e#64 + word (4 * (op.toNat - 79))) 4) :
    Returns p ⟨base, r, m⟩ (Failed (word code) r m sp) := by
  have bounds : 78 < op.toNat ∧ op.toNat ≠ 171 := by
    rcases bad with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  obtain ⟨t, run, selected⟩ := firstHandler prog size bounds.1 bounds.2 table apart reader read
  have h : AtHandler p m r base sp guard canary stop 0 0 op t := selected
  exact Returns.prepend run (h.returns_direct bad)

end BtcLean.Impl.ISA.RV64.Eval
