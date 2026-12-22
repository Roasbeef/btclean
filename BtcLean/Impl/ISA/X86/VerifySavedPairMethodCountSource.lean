import BtcLean.Impl.ISA.X86.VerifySavedPairMethodCount
import BtcLean.Impl.ISA.X86.VerifyUnlockInputOrigin

/-!
  # The selected source at the end of the flagged count write

  Establish the input source once at the signing decision. Both
  writes fit its existing frame, so the same source is available to
  the row loop without rebuilding the transaction or script.

  Checked claims:
  * The selected caller supplies the input source at the signing decision.
  * The version and input count leave every required read unchanged.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open Core.Legacy (image)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address : Word} {method : UInt8}
  {flags : Script.Flags} {origin target u t d ctor back call s start out : State}
  {tx : Tx} {input : TxIn} {i : Nat} {coin : Coin} {scratch : Memory}
  {first second : Memory}

/-- At the linked choice the active script, writer images, guard
and caller are exactly the input serializer's read-only source. -/
theorem MethodDecision.inputSource
    (h : MethodDecision flags tx i coin hash signature key ptr address method origin target u t d)
    (limits : Spend.TxLimits tx.body) (selected : tx.body.inputs.val[i]? = some input)
    (size : hash.length = 20) (bound : signature.length ≤ 520) :
    InputSource tx.body i coin hash signature d.mem := by
  let _supplied : Core.CallerMemory (BitVec 64) :=
    ⟨Core.SequenceWitness.install (image tx.body i coin) (tx.inputWitness i).isEmpty⟩
  have data := h.memory size bound
  have initial := witnessKeepsLegacy (image tx.body i coin) (tx.inputWitness i).isEmpty
  obtain ⟨storage, script⟩ := data.legacyScript size
  obtain ⟨code, ex⟩ := h.entry.text
  obtain ⟨_, _, _, _, _, _, _, tls, _⟩ := h.arguments
  refine ⟨limits, (List.getElem?_eq_some_iff.mp selected).choose, size,
    fun a ha => (data.source.keepsLegacy size a ha).trans (initial a ha),
    ⟨Eval.preserve h.choice.path code ex, ex⟩, data.source.compactImages size,
    data.source.inputReader size, storage, script, ?_⟩
  rw [h.choice.slots.2.2.2.2, h.choice.tls.symm.trans tls,
    h.choice.frame 0x6028 8 (separate (by decide) (by decide) (by decide))]
  rfl

/-- The first two fields write only within the extended serializer
frame. The input loop therefore sees the same script and caller. -/
theorem MethodWritten.countSource
    (h : MethodWritten flags tx i coin hash signature key ptr address method
      origin target u t d ctor back call scratch s)
    (count : ModeCountWritten method tx i hash signature s start out first second)
    (limits : Spend.TxLimits tx.body) (selected : tx.body.inputs.val[i]? = some input)
    (size : hash.length = 20) (bound : signature.length ≤ 520) :
    InputSource tx.body i coin hash signature out.mem := by
  apply (h.decision.inputSource limits selected size bound).after
  exact fun a k gap => (count.frame a k gap).trans
    (h.frame a k (gap.storeField 64 4832 (by decide)))

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
