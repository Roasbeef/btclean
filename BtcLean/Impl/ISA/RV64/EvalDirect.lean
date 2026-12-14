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
  have choices : (78 < op.toNat ∧ op.toNat ≠ 171) ∧
      ∀ (regs : Nat → Word) (heap : Memory),
        FailsDirect (opcodeOffset op 0) (word code) p base heap regs := by
    rcases bad with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨by decide, ?_⟩
      rw [show opcodeOffset 106 0 = 5164 by decide +kernel]
      exact fun _ _ => opReturn
    · refine ⟨by decide, ?_⟩
      rw [show opcodeOffset 186 0 = 2572 by decide +kernel]
      exact fun _ _ => checkSigAdd
  obtain ⟨⟨pc, regs, heap⟩, run, target, ⟨top, gp, tp, _, _, err⟩, _, _, ver, _, _, _,
    frame, saved, exit⟩ :=
    firstHandler prog size choices.1.1 choices.1.2 table apart reader read
  dsimp only at target top gp tp err ver frame exit
  subst pc
  have out : regs 19 ≠ 0 → DataAccess p.writable (regs 19) 4 := by
    rw [err]
    exact fun nz => (exit.out nz).1
  obtain ⟨⟨pc, live, mem⟩, bodyRun, addr, sp', gp', tp', no, cur, last, same⟩ :=
    choices.2 regs heap exit.image (top.symm ▸ exit.access) (top.symm ▸ exit.aligned)
      (top.symm ▸ exit.alt) (top.symm ▸ exit.last) out ver exit.exec
  dsimp only at addr sp' gp' tp' no cur last same
  rw [err] at same
  subst pc mem
  apply Returns.prepend (run.trans bodyRun)
  have fits : 0 + 1408 ≤ coreRV64EvalScript.size := by decide +kernel
  have image := region_mapped exit.image 0 1408
  have fetch := region_span exit.exec.2 fits
  rw [BitVec.add_zero] at image fetch
  have ex : TextAccess p base body.size := ⟨exit.exec.1, fetch⟩
  have done := retireStatus (code := word code) exit (bodyRun.mapped image ex.2) ex
    (sp'.trans top) (gp'.trans gp) (tp'.trans tp) cur last
  rw [no] at done
  obtain ⟨before, after, steps, ret, step, dest, restored, failed, status⟩ := done
  exact ⟨before, after, steps, ret, step, dest, restored, failed, _, frame, status⟩

end BtcLean.Impl.ISA.RV64.Eval
