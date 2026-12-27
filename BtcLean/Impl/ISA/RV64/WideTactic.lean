import BtcLean.Impl.ISA.RV64.WideBlock
import BtcLean.Impl.ISA.BlockTactic

/-!
  # Automatic execution on the wide RV64 machine

  The tactic reads the stretch at the current offset out of the image. The
  kernel decodes the stretch again. What remains are the memory permissions
  and the state behind the stretch.
-/

namespace BtcLean.Impl.ISA.RV64.Wide

open Lean Meta Elab Tactic
open BtcLean.Impl.Btcd.RiscV

private theorem addZero (w : Word) : w + 0 = w := BitVec.add_zero w
private theorem zeroAdd (w : Word) : 0 + w = w := BitVec.zero_add w

/-- Execute up to the next control transfer or store, or up to one of the
listed offsets. The hypothesis maps the image. The goal gives the start. -/
elab "wide_block " mapping:ident joins:num* : tactic => withMainContext do
  let cuts := joins.toList.map (·.getNat)
  applyBlock mapping cuts ``Leads ``BtcLean.Impl.Btcd.RiscV.State.mk ``leads_stretch stretch
  evalTactic (← `(tactic| decide))
  evalTactic (← `(tactic| assumption))
  evalTactic (← `(tactic|
    simp (config := { decide := true }) only [Stretch.owes, Op.execute, Op.Allowed,
      RV64.Allowed, Wide.Allowed, Btcd.RiscV.execute, Wide.execute, reg, put_apply,
      ↓reduceIte, State.pc, State.regs, State.mem, addZero, zeroAdd, BitVec.add_assoc,
      true_and]))

end BtcLean.Impl.ISA.RV64.Wide
