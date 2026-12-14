import BtcLean.Impl.ISA.RV64.EvalOversize
import BtcLean.Impl.ISA.RV64.EvalPayloadReturn

/-!
  # Reporting an oversized payload after the RV64 reader returns

  Checked claims:
  * The stored pointers give the exact length allocated by the reader.
  * The size branch precedes opcode dispatch and reaches the common
    cleanup with the optional status set to five.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Payload

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.Verify (report)

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop} {m : Memory}
  {sp base buf : Word} {regs : Nat → Word} {token : Script.Token}

/-- The actual vector size sends the interpreter directly to cleanup.
The alternate stack is empty and the reader allocation is still live. -/
theorem rejectSize
    (image : Text.Mapped base coreRV64EvalScript m)
    (ex : TextAccess p base coreRV64EvalScript.size)
    (access : Span p.readable sp 1744) (aligned : sp.toNat % 8 = 0)
    (top : regs 2 = sp) (ok : regs 10 = 1)
    (alt : readLE m (sp + 336) 8 = 0) (last : readLE m (sp + 344) 8 = 0)
    (out : regs 19 ≠ 0 → DataAccess p.writable (regs 19) 4)
    (reader : Heap.Fresh live p.readable p.writable 0 0 buf token.data.length)
    (vec : Output.Holds m (sp + 312) buf (buf + word token.data.length) token.data)
    (large : 520 < token.data.length) :
    ∃ rs, CheckedTrace p ⟨base + 400, regs, m⟩
        ⟨base + 538, rs, report m (regs 19) 5⟩ ∧
      rs 2 = sp ∧ rs 3 = regs 3 ∧ rs 4 = regs 4 ∧ rs 8 = 0 ∧ rs 26 = 0 ∧ rs 25 = 0 := by
  have fits : 0 + 1408 ≤ coreRV64EvalScript.size := by decide +kernel
  have code := region_mapped image 0 1408
  have fetch := region_span ex.2 fits
  rw [BitVec.add_zero] at code fetch
  have text : TextAccess p base body.size := ⟨ex.1, fetch⟩
  have within := reader.2.2.2.1
  obtain ⟨⟨pc, test, mem⟩, path, atTest, stack, gp, tp, err, same⟩ :=
    tooLarge (r := regs) code (top.symm ▸ access) (top.symm ▸ aligned) ok
      (by rw [top, lengthOfFits vec (by omega)]; exact large) text
  dsimp only at atTest stack gp tp err same
  subst pc mem
  obtain ⟨mapped, exec⟩ := executableWindow image ex oversizeCode_eq
    (by decide) (by decide) (by decide +kernel)
  have stk := stack.trans top
  obtain ⟨⟨addr, rs, after⟩, run, dest, held, g, th, no, cur, endAlt, status⟩ :=
    recordOversize (r := test) mapped (stk.symm ▸ access) (stk.symm ▸ aligned)
      (stk.symm ▸ alt) (stk.symm ▸ last) (by rw [err]; exact out) exec
  dsimp only at dest held g th no cur endAlt status
  rw [BitVec.add_assoc] at dest
  rw [err] at status
  subst addr after
  exact ⟨rs, path.trans run, held.trans stk, g.trans gp, th.trans tp, no, cur, endAlt⟩

end BtcLean.Impl.ISA.RV64.Eval.Payload
