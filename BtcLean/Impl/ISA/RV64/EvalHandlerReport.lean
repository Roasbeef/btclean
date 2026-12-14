import BtcLean.Impl.ISA.RV64.EvalFirstHandler

/-!
  # Returning an error after RV64 opcode dispatch

  A handler reports a status and reaches the shared cleanup block
  with the two empty alternate stack bounds. The common return
  restores the saved registers and the caller's frame.

  Checked claims:
  * A checked handler path with these effects returns false with
    the indicated optional status, at any opcode position.
-/

namespace BtcLean.Impl.ISA.RV64.Eval

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64.Verify (report)

set_option maxRecDepth 65536

variable {p : Permissions} {r : Nat → Word} {m : Memory}
  {base sp guard canary stop : Word} {op : UInt8} {pos count : Nat} {t : State}

/-- A checked handler that publishes a failure and loads the two
empty alternate stack bounds returns through the saved caller. -/
theorem AtHandler.returns_report {code : Word}
    (h : AtHandler p m r base sp guard canary stop pos count op t)
    (take : Text.Mapped base coreRV64EvalScript t.mem →
      Span p.readable (t.regs 2) 1744 → (t.regs 2).toNat % 8 = 0 →
      readLE t.mem (t.regs 2 + 336) 8 = 0 → readLE t.mem (t.regs 2 + 344) 8 = 0 →
      (t.regs 19 ≠ 0 → DataAccess p.writable (t.regs 19) 4) →
      TextAccess p base coreRV64EvalScript.size →
      CheckedArrives p ⟨base + opcodeOffset op count, t.regs, t.mem⟩ (fun u =>
        u.pc = base + 538 ∧ u.regs 2 = t.regs 2 ∧ u.regs 3 = t.regs 3 ∧ u.regs 4 = t.regs 4 ∧
        u.regs 8 = 0 ∧ u.regs 26 = 0 ∧ u.regs 25 = 0 ∧
        u.mem = report t.mem (t.regs 19) code)) :
    Returns p t (Failed code r m sp) := by
  obtain ⟨pc, regs, heap⟩ := t
  obtain ⟨target, ⟨top, gp, tp, _, _, err⟩, _, _, _, _, _, _, frame, saved, exit⟩ := h
  dsimp only at target top gp tp err frame exit take
  subst pc
  have out : regs 19 ≠ 0 → DataAccess p.writable (regs 19) 4 := by
    rw [err]
    exact fun nz => (exit.out nz).1
  obtain ⟨⟨pc, live, mem⟩, bodyRun, addr, sp', gp', tp', no, cur, last, same⟩ :=
    take exit.image (top.symm ▸ exit.access) (top.symm ▸ exit.aligned)
      (top.symm ▸ exit.alt) (top.symm ▸ exit.last) out exit.exec
  dsimp only at addr sp' gp' tp' no cur last same
  rw [err] at same
  subst pc mem
  apply Returns.prepend bodyRun
  have fits : 0 + 1408 ≤ coreRV64EvalScript.size := by decide +kernel
  have image := region_mapped exit.image 0 1408
  have fetch := region_span exit.exec.2 fits
  rw [BitVec.add_zero] at image fetch
  have ex : TextAccess p base body.size := ⟨exit.exec.1, fetch⟩
  have done := retireStatus (code := code) exit (bodyRun.mapped image ex.2) ex
    (sp'.trans top) (gp'.trans gp) (tp'.trans tp) cur last
  rw [no] at done
  obtain ⟨before, after, steps, ret, step, dest, restored, failed, status⟩ := done
  exact ⟨before, after, steps, ret, step, dest, restored, failed, _, frame, status⟩

end BtcLean.Impl.ISA.RV64.Eval
