import BtcLean.Impl.ISA.RV64.VerifyPairExampleStack
import BtcLean.Impl.ISA.Spend.PairAgreement

/-!
  # RV64 entry obligations for the concrete two-push example

  Only the runtime responses remain parameters here. In particular,
  the script bytes, both complete token reads and the template
  inputs follow from the same initial fixture.

  Checked claims:
  * The locking script parses as direct zero data followed by PUSHDATA1 of one.
  * The remaining hypotheses for PairEntry are exactly the fill and heap contracts.
-/

namespace BtcLean.Impl.ISA.RV64.VerifyPairExample

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open EngineWitness (interval separate Segment)
open Verify
open VerifyWitness (sp low fill away)

set_option maxRecDepth 16384

/-- The first token is a direct one-byte push of zero. -/
def first : Script.Token := ⟨1, [0]⟩

/-- The second token uses a one-byte length field and a one-byte payload. -/
def second : Script.Token := ⟨76, [1]⟩

/-- The first push leaves precisely the length-prefixed second push,
which consumes the remainder. -/
theorem decoded :
    Script.Token.read 1 [0, 76, 1, 1] = some (first, [76, 1, 1]) ∧
    Script.Token.read 76 [1, 1] = some (second, []) := by decide +kernel

/-- The replay fixture supplies every input of the two-push theorem
apart from the two external service contracts at reached calls. -/
theorem entryOfRuntime {response : State → Option State}
    (fills : Memset.Runtime permissions fill response)
    (heap : PairResources permissions live live fill 0x5300 response 0 sp 0x6028 0x3000 0x3005
      regs memory first second) :
    PairEntry permissions live live response memory regs 0 sp low fill 0x5300 PushExample.bytes
      first second PositiveExample.flags (PositiveExample.tx.inputWitness PositiveExample.index) :=
  ⟨0x6028, 0xc0ffee, 0x3000, 0x3005, loaded, frames, environment, fills, ready, rfl,
    by decide, by decide, by decide, unlocking, locking, rfl, away (by decide),
    away (by decide), readable (by decide), kept (by decide), kept (by decide),
    kept (by decide +kernel), kept (by decide +kernel), copy, suffix, (noBulk response).1,
    tables, (noBulk response).2, heap⟩

end BtcLean.Impl.ISA.RV64.VerifyPairExample
