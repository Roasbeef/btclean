import BtcLean.Impl.ISA.RV64.EvalDupRequest
import BtcLean.Impl.ISA.RV64.EvalFirstHandler

/-!
  # Reaching OP_DUP with the final cursor on RV64

  The one-byte locking script ends at the same cursor used by
  the final depth check. The dispatch charges one operation and
  reads entry 39 of the linked table.

  Checked claims:
  * The linked interpreter reaches OP_DUP with the cursor at
    the script end and a balanced condition stack.
  * The interpreter keeps its caller's live registers and the
    memory outside its frames and the initial output fields.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Dup

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {p : Permissions} {base sp array slot buf ptr : Word}
  {r regs : Nat → Word} {m : Memory} {n : Nat}

/-- A single OP_DUP reaches its linked handler with no remaining
script bytes, no open conditionals and the caller's exit frame. -/
theorem enter {guard canary data stop : Word}
    (prog : Program p m base sp guard canary r data stop [0x76])
    (table : Text.Mapped (base + 1318 + 0x365c6e#64) coreRV64EvalDispatch m)
    (apart : Numeric.SeparateData r sp (base + 1318 + 0x365c6e#64) coreRV64EvalDispatch.size)
    (reader : DisjointRead (sp + -112) 112 (base + 1318 + 0x365c6e#64) coreRV64EvalDispatch.size)
    (read : DataAccess p.readable (base + 1318 + 0x365c6e#64 + 156) 4) :
    CheckedArrives p ⟨base, r, m⟩ (fun t =>
      t.pc = base + 4600 ∧ Live r sp t.regs ∧ t.regs 27 = stop ∧
      readLE t.mem (sp + 208) 8 = stop ∧ readLE t.mem (sp + 96) 8 = 0 ∧
      AfterRead r m t.mem sp ∧ ∃ saved, ExitFrame p saved t.mem base sp guard canary r) := by
  obtain ⟨t, path, decoded, frame, mask, saved, exit⟩ :=
    firstTokenWithMask prog (by decide) (by decide)
  obtain ⟨u, route, ⟨pc, live, _, _, _, _, _, last, kept, final⟩, next, balanced⟩ :=
    handlerAtWithCursor prog decoded frame mask exit (by decide) (by decide)
      table apart reader (fun _ _ _ => read)
  have target : opcodeOffset 0x76 0 = 4600 := by decide +kernel
  rw [target] at pc
  rw [show (1 : Word) = stop - data from prog.view.distance.symm,
    BitVec.add_comm data, BitVec.sub_add_cancel] at next
  exact ⟨u, path.trans route, pc, live, last, next, balanced, kept, final⟩

end BtcLean.Impl.ISA.RV64.Eval.Dup
