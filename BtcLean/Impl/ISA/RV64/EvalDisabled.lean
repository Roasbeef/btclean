import BtcLean.Impl.ISA.RV64.EvalMask
import BtcLean.Impl.ISA.RV64.EvalDisabledError
import BtcLean.Impl.ISA.RV64.EvalOverCount
import BtcLean.Impl.ISA.Spend.Disabled

/-!
  # A disabled first opcode in the linked RV64 interpreter

  The base interpreter charges one operation, tests the mask it
  installed before the reader call and branches to the error path.

  Checked claims:
  * For a disabled first byte the linked interpreter returns false
    with status 16 when requested, independently of the suffix.
  * The return restores the saved registers and preserves every
    read outside both frames, the execution fields and error slot.
-/

namespace BtcLean.Impl.ISA.RV64.Eval

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {p : Permissions} {r : Nat → Word} {m : Memory}
  {base sp guard canary data stop : Word} {op : UInt8} {tail : List UInt8}

/-- A disabled first opcode in a base script within the byte limit
returns false and optionally reports SCRIPT_ERR_DISABLED_OPCODE. -/
theorem returns_disabled (prog : Program p m base sp guard canary r data stop (op :: tail))
    (size : (op :: tail).length ≤ 10000) (bad : (Script.Opcode.ofByte op).isDisabled = true) :
    Returns p ⟨base, r, m⟩ (Failed 16 r m sp) := by
  have high := Spend.disabled_counted bad
  obtain ⟨⟨pc, rs, heap⟩, run, ⟨site, ⟨top, gp, tp, _, _, err⟩, ok, ver, _, _, _, _, _, old,
    _, _, opcode, vec⟩, frame, mask, saved, exit⟩ :=
    firstTokenWithMask prog size (.inr (by omega))
  dsimp only at site top gp tp err ok ver old opcode vec frame mask exit
  subst pc
  have fits : 0 + 1408 ≤ coreRV64EvalScript.size := by decide +kernel
  have code := region_mapped exit.image 0 1408
  have fetch := region_span exit.exec.2 fits
  have safe := region_apart prog.ready.safe fits
  rw [BitVec.add_zero] at code fetch safe
  have ex : TextAccess p base body.size := ⟨exit.exec.1, fetch⟩
  have noData : (readLE heap (sp + 320) 8 - readLE heap (sp + 312) 8).toNat ≤ 520 := by
    have endPtr := vec.2.1
    rw [BitVec.add_assoc] at endPtr
    rw [vec.1, show readLE heap (sp + 320) 8 = 0 from endPtr]
    decide
  obtain ⟨⟨pc, regs, out⟩, chargedRun, dest, arg, mem, keep⟩ :=
    charge (r := rs) (n := op.toNat) (count := 0) code (top.symm ▸ safe)
      (top.symm ▸ prog.access) (top.symm ▸ prog.write) (top.symm ▸ prog.aligned)
      ok ver (top.symm ▸ noData) (top.symm ▸ opcode) high (Nat.le_of_lt_succ op.toNat_lt)
      (top.symm ▸ old) (by decide) ex
  dsimp only at dest arg mem keep
  rw [ite_eq_left (by decide)] at dest
  rw [top] at mem
  subst pc out
  have now := code.afterStore 8 (word (0 + 1)) (safe.storeField 72 8 (by decide))
  have stack := (keep 2 (by decide)).trans top
  have bits : readLE (charged heap sp 0) (sp + 64) 8 = enabledMask := by
    change readLE heap (sp + 64) 8 = enabledMask at mask
    simp (disch := decide) only [charged, DisjointRead.read_field, mask]
  obtain ⟨⟨pc, live, out⟩, branch, addr, same, kept⟩ :=
    disabledBranch (r := regs) now ex (stack.symm ▸ prog.access) (stack.symm ▸ prog.aligned)
      arg (stack.symm ▸ bits) bad
  dsimp only at addr same kept
  subst pc out
  apply Returns.prepend (run.trans (chargedRun.trans branch))
  obtain ⟨before, after, path, ret, step, addr, restored, failed, status⟩ :=
    returns_disabledError (regs := live) (exit.charge prog.ready.safe 0)
      ((kept 2 (by decide) (by decide)).trans stack)
      ((kept 3 (by decide) (by decide)).trans ((keep 3 (by decide)).trans gp))
      ((kept 4 (by decide) (by decide)).trans ((keep 4 (by decide)).trans tp))
      ((kept 19 (by decide) (by decide)).trans ((keep 19 (by decide)).trans err))
  exact ⟨before, after, path, ret, step, addr, restored, failed, _, frame.charge 0, status⟩

end BtcLean.Impl.ISA.RV64.Eval
