import BtcLean.Impl.ISA.RV64.EvalTable
import BtcLean.Impl.ISA.RV64.EvalAfterRead

/-!
  # RV64 dispatch of the uncounted table entries

  The interpreter dispatches OP_1NEGATE, OP_RESERVED and OP_1
  through OP_16 without charging an operation.

  Checked claims:
  * OP_RESERVED selects the error handler. The other 17 opcodes
    reach the number handler with both copies of the opcode intact.
-/

namespace BtcLean.Impl.ISA.RV64.Eval

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {p : Permissions} {r : Nat → Word} {m : Memory} {base : Word} {i : Nat}

/-- After a successful read of an uncounted opcode above OP_PUSHDATA4,
the active base interpreter takes OP_RESERVED to offset 840 and all
the small numbers to offset 1420 without writing to memory. -/
theorem uncountedTarget (image : Text.Mapped base coreRV64EvalScript m)
    (ex : TextAccess p base coreRV64EvalScript.size)
    (tab : Text.Mapped (base + 1318 + 0x365c6e#64) coreRV64EvalDispatch m)
    (read : DataAccess p.readable (base + 1318 + 0x365c6e#64 + word (4 * i)) 4)
    (access : Span p.readable (r 2) 1744) (aligned : (r 2).toNat % 8 = 0)
    (success : r 10 = 1) (version : r 22 = 0) (active : r 24 = -1)
    (size : (readLE m (r 2 + 320) 8 - readLE m (r 2 + 312) 8).toNat ≤ 520)
    (op : readLE m (r 2 + 204) 4 = word (79 + i)) (bound : i ≤ 17) :
    CheckedArrives p ⟨base + 400, r, m⟩ (fun t =>
      t.pc = base + (if i = 1 then 840 else 1420) ∧ t.mem = m ∧
      t.regs 11 = word (79 + i) ∧ t.regs 12 = word (79 + i) ∧
      ∀ j, j ∉ [8, 11, 12, 13, 14, 15] → t.regs j = r j) := by
  have fits : 0 + 1408 ≤ coreRV64EvalScript.size := by decide +kernel
  have code := region_mapped image 0 1408
  have span := region_span ex.2 fits
  rw [BitVec.add_zero] at code span
  obtain ⟨⟨pc, a, out⟩, first, dest, arg, copy, same, keep⟩ :=
    afterRead code access aligned success version active size op (by omega) ⟨ex.1, span⟩
  dsimp only at dest arg copy same keep
  rw [ite_eq_left (by omega)] at dest
  subst pc out
  obtain ⟨t, last, target, mem, regs, _⟩ :=
    tableTarget image ex tab (fun _ => read) arg (by omega)
  have cases : ∀ j < 18, handlerOffset j = if j = 1 then 840 else 1420 := by decide +kernel
  rw [cases i (by omega)] at target
  refine ⟨t, first.trans last, target, mem, (regs 11 (by decide) (by decide) (by decide)).trans arg,
    (regs 12 (by decide) (by decide) (by decide)).trans copy, ?_⟩
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
  obtain ⟨j8, j11, j12, j13, j14, j15⟩ := hj
  exact (regs j j13 j14 j15).trans (keep j (by simp [j8, j11, j12, j14, j15]))

end BtcLean.Impl.ISA.RV64.Eval
