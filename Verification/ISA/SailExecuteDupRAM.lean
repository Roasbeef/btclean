import SailExecuteSplitRAM
import SailExecuteDupLoaded

/-!
  # The concrete OP_DUP caller under ordinary RAM

  Preserve the selected input, both programs and all response
  addresses. The deep stack link and the whole 1,003-slot main
  stack are in ordinary RAM.

  Checked claims:
  * The concrete caller meets the restricted RV64 memory policy.
  * Restricting executable addresses retains the deeper DupN frame.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.DupFixture

open BtcLean.Impl.Btcd.RiscV
open EngineWitness (old live respond window returnedPtrs)
open EngineWitness.Split (regs)
open EngineWitness.Dup (memory)
open PushFixture (ram below)
open Spend (PushSequence)
open Execute (DupEntry DupFrame dispatchBase)

set_option maxRecDepth 65536

variable {i count : Nat} {sig : List UInt8} {first : Script.Token}

/-- The selected input header and pointer slot remain readable
with the interrupt-controller range excluded. -/
def entry (valid : i < count) (fit : count ≤ 2 ^ 21) (small : sig.length ≤ 10000) :
    Spend.Entry (DataAccess ram.readable) (memory i count sig) old
      (regs i [118] 13) (regs i [118] 14) i count sig.length :=
  Spend.SplitFixture.entry valid fit (EngineWitness.Dup.ordered valid fit small)
    (fun _ align hi => ⟨align, below hi⟩)

/-- The selected scripts, allocation replies and deeper helper
permissions all hold with ordinary RAM. -/
theorem machine (valid : i < count) (fit : count ≤ 2 ^ 21)
    (unlock : PushSequence sig [first]) (small : sig.length ≤ 10000) :
    DupEntry ram live respond (memory i count sig) (regs i [118]) old 0x5000
      (entry valid fit small) sig := by
  obtain ⟨base, helper, extra, guard, _⟩ := EngineWitness.Dup.machine valid fit unlock small
  refine ⟨SplitFixture.toRAM small (by decide) base rfl rfl rfl, helper, extra, guard, ?_⟩
  intro vm pair main alt s ret
  obtain ⟨rfl, rfl, rfl, rfl⟩ := returnedPtrs ret
  have h := EngineWitness.Dup.frame
  refine ⟨⟨h.link.1, below (by decide)⟩, h.write, h.clear, h.away, h.flag,
    EngineWitness.interval (by decide) ?_⟩
  intro x lo hi
  exact .inr ⟨le_trans (by decide) lo, hi.trans_le (by decide)⟩

/-- DupN frame access uses only the data permissions, unchanged
when restricting fetches to the certified helper and caller images. -/
theorem narrow {vm main : Word} (h : DupFrame ram (dispatchBase old) vm main 1003) :
    DupFrame (withinImages ram DupImages) (dispatchBase old) vm main 1003 :=
  ⟨h.link, h.write, h.clear, h.away, h.flag, h.items⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.DupFixture.machine
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.DupFixture.narrow

end BtcLean.Impl.ISA.RV64.SailCheck.DupFixture
