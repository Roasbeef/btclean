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
  obtain ⟨⟨pc, regs, heap⟩, run, target, ⟨top, gp, tp, stk, _, err⟩, _, _, _, _, _, _,
    frame, saved, exit⟩ :=
    firstHandler prog size (Spend.stackUser_range bad).1 (Spend.stackUser_range bad).2
      table apart reader read
  dsimp only at target top gp tp stk err frame exit
  subst pc
  have field := Numeric.fieldAfterRead frame child safe
  have still : readLE heap (regs 9 + 8) 8 = readLE heap (regs 9) 8 := by
    rw [stk, show readLE heap (r 10 + 8) 8 = readLE m (r 10 + 8) 8 from
      field 8 8 (by decide), empty]
    exact (show readLE heap (r 10) 8 = readLE m (r 10) 8 by
      simpa using field 0 8 (by decide)).symm
  have out : regs 19 ≠ 0 → DataAccess p.writable (regs 19) 4 := by
    rw [err]
    exact fun nz => (exit.out nz).1
  obtain ⟨⟨pc, live, mem⟩, bodyRun, addr, sp', gp', tp', no, cur, last, same⟩ :=
    underflow (r := regs) bad exit.image (top.symm ▸ exit.access) (top.symm ▸ exit.aligned)
      (top.symm ▸ exit.alt) (top.symm ▸ exit.last) out (stk.symm ▸ stack) (stk.symm ▸ sa)
      still load exit.exec
  dsimp only at addr sp' gp' tp' no cur last same
  rw [err] at same
  subst pc mem
  apply Returns.prepend (run.trans bodyRun)
  have fits : 0 + 1408 ≤ coreRV64EvalScript.size := by decide +kernel
  have code := region_mapped exit.image 0 1408
  have fetch := region_span exit.exec.2 fits
  rw [BitVec.add_zero] at code fetch
  have ex : TextAccess p base body.size := ⟨exit.exec.1, fetch⟩
  have done := retireStatus (code := 17) exit (bodyRun.mapped code ex.2) ex
    (sp'.trans top) (gp'.trans gp) (tp'.trans tp) cur last
  rw [no] at done
  obtain ⟨before, after, steps, ret, step, dest, restored, failed, status⟩ := done
  exact ⟨before, after, steps, ret, step, dest, restored, failed, _, frame, status⟩

end BtcLean.Impl.ISA.RV64.Eval
