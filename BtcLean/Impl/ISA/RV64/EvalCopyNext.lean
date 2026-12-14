import BtcLean.Impl.ISA.RV64.EvalPayloadReturn
import BtcLean.Impl.ISA.RV64.EvalLimitNext

/-!
  # The linked loop after a nonfinal RV64 stack copy

  Checked claims:
  * For a legal stack depth and a nonempty suffix, the linked
    interpreter advances by one opcode position.
  * Execution returns to the loop with the active sentinel restored
    and no changes to memory or the other saved arguments.
-/

namespace BtcLean.Impl.ISA.RV64.Eval

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word extend_small)

set_option maxRecDepth 65536

variable {base a sp : Word} {p : Permissions} {regs : Nat → Word} {m : Memory} {n pos : Nat}

/-- The linked copy continuation advances to the reader loop for
any nonempty suffix, incrementing the opcode position exactly once. -/
theorem copyNext
    (image : Text.Mapped base coreRV64EvalScript m)
    (ex : TextAccess p base coreRV64EvalScript.size)
    (access : Span p.readable sp 1744) (aligned : sp.toNat % 8 = 0)
    (alt : readLE m (sp + 336) 8 = 0) (last : readLE m (sp + 344) 8 = 0)
    (top : regs 2 = sp)
    (stack : Span p.readable (regs 9) 24) (sa : (regs 9).toNat % 8 = 0)
    (inv : Text.Mapped (base + 0x2ab478#64) coreRV64InverseThree m)
    (read : DataAccess p.readable (base + 0x2ab478#64) 8)
    (start : readLE m (regs 9) 8 = a)
    (finish : readLE m (regs 9 + 8) 8 = a + BitVec.ofNat 64 (24 * n))
    (size : n ≤ 1000) (more : (readLE m (sp + 208) 8).toNat < (regs 27).toNat)
    (index : regs 23 = word pos) (small : pos < 10000) :
    ∃ next, CheckedTrace p ⟨base + 1376, regs, m⟩ ⟨base + 372, next, m⟩ ∧
      next 23 = word (pos + 1) ∧ next 24 = -1 ∧
      ∀ j, j ∉ [12, 14, 15, 20, 23, 24, 25, 26] → next j = regs j := by
  have fits : 0 + 1408 ≤ coreRV64EvalScript.size := by decide +kernel
  have mapped := region_mapped image 0 1408
  have fetch := region_span ex.2 fits
  rw [BitVec.add_zero] at mapped fetch
  obtain ⟨⟨pc, rs, mem⟩, run, addr, same, active, kept⟩ :=
    copyLimit mapped (top.symm ▸ access) (top.symm ▸ aligned) stack sa inv read
      start finish (top.symm ▸ alt) (top.symm ▸ last) size ⟨ex.1, fetch⟩
  dsimp only at addr same active kept
  subst pc mem
  obtain ⟨code, exec⟩ :=
    executableWindow image ex limitCode_eq (by decide) (by decide) (by decide +kernel)
  have cur := (kept 2 (by decide)).trans top
  obtain ⟨⟨dest, next, heap⟩, trace, target, eq, step, done⟩ :=
    advance (r := rs) code (cur.symm ▸ access) (cur.symm ▸ aligned) exec
  dsimp only at target eq step done
  rw [cur, kept 27 (by decide), ite_eq_left more, BitVec.add_assoc] at target
  subst dest heap
  rw [BitVec.add_assoc] at trace
  rw [kept 23 (by decide), index, show word pos + 1 = word (pos + 1) from
    (BitVec.ofNat_add pos 1).symm, extend_small (by omega)] at step
  refine ⟨next, run.trans trace, step, (done _ (by decide) (by decide)).trans active, ?_⟩
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
  obtain ⟨h12, h14, h15, h20, h23, h24, h25, h26⟩ := hj
  refine (done j h15 h23).trans (kept j ?_)
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
  exact ⟨h12, h14, h15, h20, h24, h25, h26⟩

end BtcLean.Impl.ISA.RV64.Eval
