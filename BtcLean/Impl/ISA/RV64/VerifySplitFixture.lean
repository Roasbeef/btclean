import BtcLean.Impl.ISA.RV64.VerifySplitSpend
import BtcLean.Impl.ISA.RV64.VerifySplitFixtureStack
import BtcLean.Impl.ISA.RV64.VerifySplitPoolRuntime
import BtcLean.Impl.ISA.RV64.VerifySequenceFixtureRelease

/-!
  # Concrete RV64 Core caller for one push in each script

  The input's scriptSig and the selected coin's scriptPubKey reside
  in distinct regions. A single deterministic service supplies both
  interpreter calls and destruction of the two-element stack.

  Checked claims:
  * The represented caller supplies the protected constants and slots.
  * For one complete nonempty push per script and flags clear, the
    original verifier returns the selected input's Script verdict.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture

open Verify
open VerifyWitness (sp low fill away)
open VerifySequencePool (permissions respond)
open VerifySequenceFixture (regs live frames range kept writable bounded)

set_option maxRecDepth 65536

/-- The helper frame admits writes and misses all three constants
and the loader slot reused at the second call. -/
theorem gaps : SplitGaps permissions 0 low :=
  ⟨writable (by decide) (by decide), away (by decide +kernel),
    away (by decide +kernel), away (by decide +kernel), away (by decide)⟩

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The concrete RV64 Core invocation returns the independent verdict
for the selected pair of one-push scripts with all flags clear. -/
theorem agrees {coins : List Coin} {tx : Tx} {input : TxIn} {coin : Coin} {i : Nat}
    {first op : UInt8} {rest tail : List UInt8} {left token : Script.Token}
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (sig : input.scriptSig.code.val = first :: rest)
    (pk : coin.output.scriptPubKey.code.val = op :: tail)
    (unlock : Script.Token.read first rest = some (left, []))
    (nonempty : 0 < left.data.length) (limit : left.data.length ≤ 520)
    (lock : Script.Token.read op tail = some (token, []))
    (pos : 0 < token.data.length) (bound : token.data.length ≤ 520) :
    SplitRun permissions live live fill 0x5300 respond 0 sp low 0x6028 regs
      (memory (first :: rest) (op :: tail)) left.data token.data
      (Script.scriptCheck .none coins i tx) := by
  have size := Core.SplitScript.single unlock limit
  have small := Spend.payloadLength lock bound
  obtain ⟨_, sigRead, sigSpan⟩ := sigRange size
  obtain ⟨apart, seen, held⟩ := range small
  refine returns_splitPush ordered selected spent sig pk unlock nonempty limit lock pos bound
    (loaded small) frames (environment small) VerifySequencePool.fills (ready small)
    rfl (by decide) (by decide) (by decide) (by decide) (by rw [sig]; exact unlocking small size)
    sigRead sigSpan (locking small) rfl (away (by decide)) apart seen (kept (by decide))
    held (kept (by decide +kernel)) (kept (by decide +kernel)) (copy small) (suffix small _)
    (tables small) (legacy small) gaps (pushLibrary small _) (library small _) ?_
  refine ⟨VerifySequencePool.unlockHeap bounded limit, ?_, ?_⟩
  · intro s t u buf fresh ptr push _ _
    exact VerifySequencePool.splitRuntime bounded push limit bound u
  · intro u v fresh ptr array addr start _ _ _
    exact VerifySequenceFixture.releases _ _ _ _

end BtcLean.Impl.ISA.RV64.VerifySplitFixture
