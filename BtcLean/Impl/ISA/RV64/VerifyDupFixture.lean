import BtcLean.Impl.ISA.RV64.VerifyDupSpend
import BtcLean.Impl.ISA.RV64.VerifyDupTableFixture
import BtcLean.Impl.ISA.RV64.VerifyDupPoolRuntime
import BtcLean.Impl.ISA.RV64.VerifySplitFixture

/-!
  # Concrete RV64 Core caller for OP_DUP

  The installed data include the dispatch entry selected by OP_DUP.
  The pool supplies each reached allocation, transfer and release.

  Checked claims:
  * One complete nonempty unlocking push followed by OP_DUP returns
    the selected input's Script verdict with all flags clear.
-/

namespace BtcLean.Impl.ISA.RV64.VerifyDupFixture

open VerifySplitFixture
open Verify
open VerifyWitness (sp low fill away)
open VerifySequencePool (permissions respond)
open VerifySequenceFixture (regs live frames range kept writable bounded)

set_option maxRecDepth 65536

/-- With one unlocking item and OP_DUP, the linked verifier on
the concrete caller returns the independent per-input verdict. -/
theorem agrees {coins : List Coin} {tx : Tx} {input : TxIn} {coin : Coin} {i : Nat}
    {first : UInt8} {rest : List UInt8} {left : Script.Token}
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = first :: rest)
    (pk : coin.output.scriptPubKey.code.val = [118])
    (unlock : Script.Token.read first rest = some (left, []))
    (nonempty : 0 < left.data.length) (limit : left.data.length ≤ 520) :
    DupRun permissions live live fill 0x5300 respond 0 sp low 0x6028 regs
      (memory (first :: rest) [118]) left.data
      (Script.scriptCheck .none coins i tx) := by
  have size := Core.SplitScript.single unlock limit
  have small : ([118] : List UInt8).length ≤ 10000 := by decide
  obtain ⟨_, sigRead, sigSpan⟩ := sigRange size
  obtain ⟨apart, seen, held⟩ := range small
  refine returns_dup ordered selected spent sig pk unlock nonempty limit
    (loaded small) frames (environment small) VerifySequencePool.fills (ready small)
    rfl (by decide) (by decide) (by decide) (by decide) (by rw [sig]; exact unlocking small size)
    sigRead sigSpan (locking small) rfl (away (by decide)) apart seen (kept (by decide))
    held (kept (by decide +kernel)) (kept (by decide +kernel)) (copy small) (suffix small _)
    (tables small) (legacy small) dupTable gaps (pushLibrary small _) (library small _) ?_
  refine ⟨VerifySequencePool.unlockHeap bounded limit, ?_, ?_⟩
  · intro s t u buf fresh ptr push _ _
    exact VerifySequencePool.dupRuntime bounded push nonempty limit u
  · intro u v fresh ptr array addr start _ _ _
    exact VerifySequenceFixture.releases _ _ _ _

end BtcLean.Impl.ISA.RV64.VerifyDupFixture
