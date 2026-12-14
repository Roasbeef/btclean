import BtcLean.Impl.ISA.RV64.EvalHandlerReport
import BtcLean.Impl.ISA.RV64.EvalStackHandlers

/-!
  # Empty main stack failure from RV64 EvalScript entry

  The original stack header lies outside the interpreter and reader
  frames. The first token leaves its two equal pointers intact.

  Checked claims:
  * For the listed first bytes the interpreter returns false with
    optional status 17 for every suffix within the byte limit.
  * The saved registers, caller memory outside the frames and
    output fields survive the return.
-/

namespace BtcLean.Impl.ISA.RV64.Eval

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {p : Permissions} {r : Nat → Word} {m : Memory}
  {base sp guard canary data stop : Word} {op : UInt8} {tail : List UInt8}

/-- The selected stack operation reports underflow at any active
position when the empty stack pointers still agree. -/
theorem AtHandler.returns_underflow {pos : Nat} {t : State}
    (h : AtHandler p m r base sp guard canary stop pos 0 op t)
    (bad : op ∈ Spend.stackUsers)
    (stack : Span p.readable (r 10) 24) (sa : (r 10).toNat % 8 = 0)
    (safe : Numeric.SeparateData r sp (r 10) 24)
    (child : DisjointRead (sp + -112) 112 (r 10) 24)
    (empty : readLE m (r 10 + 8) 8 = readLE m (r 10) 8)
    (load : DataAccess p.readable (base + 0x2ab478#64) 8) :
    Returns p t (Failed 17 r m sp) := by
  have ⟨_, ⟨_, _, _, stk, _, _⟩, _, _, _, _, _, _, frame, _⟩ := h
  have field := Numeric.fieldAfterRead frame child safe
  have still : readLE t.mem (t.regs 9 + 8) 8 = readLE t.mem (t.regs 9) 8 := by
    rw [stk, show readLE t.mem (r 10 + 8) 8 = readLE m (r 10 + 8) 8 from
      field 8 8 (by decide), empty]
    exact (show readLE t.mem (r 10) 8 = readLE m (r 10) 8 by
      simpa using field 0 8 (by decide)).symm
  apply h.returns_report
  intro mapped access align alt last out ex
  exact underflow (r := t.regs) bad mapped access align alt last out (stk.symm ▸ stack)
    (stk.symm ▸ sa) still load ex

/-- The first instruction needs a main stack item. Starting with an
empty vector, the linked interpreter returns SCRIPT_ERR_INVALID_STACK_OPERATION. -/
theorem returns_underflow (prog : Program p m base sp guard canary r data stop (op :: tail))
    (size : (op :: tail).length ≤ 10000) (bad : op ∈ Spend.stackUsers)
    (table : Text.Mapped (base + 1318 + 0x365c6e#64) coreRV64EvalDispatch m)
    (apart : Numeric.SeparateData r sp (base + 1318 + 0x365c6e#64) coreRV64EvalDispatch.size)
    (reader : DisjointRead (sp + -112) 112 (base + 1318 + 0x365c6e#64) coreRV64EvalDispatch.size)
    (read : op.toNat - 79 ≤ 107 → DataAccess p.readable
      (base + 1318 + 0x365c6e#64 + word (4 * (op.toNat - 79))) 4)
    (stack : Span p.readable (r 10) 24) (sa : (r 10).toNat % 8 = 0)
    (safe : Numeric.SeparateData r sp (r 10) 24)
    (child : DisjointRead (sp + -112) 112 (r 10) 24)
    (empty : readLE m (r 10 + 8) 8 = readLE m (r 10) 8)
    (load : DataAccess p.readable (base + 0x2ab478#64) 8) :
    Returns p ⟨base, r, m⟩ (Failed 17 r m sp) := by
  obtain ⟨t, run, selected⟩ :=
    firstHandler prog size (Spend.stackUser_range bad).1 (Spend.stackUser_range bad).2
      table apart reader read
  have h : AtHandler p m r base sp guard canary stop 0 0 op t := selected
  exact Returns.prepend run (h.returns_underflow bad stack sa safe child empty load)

end BtcLean.Impl.ISA.RV64.Eval
