import BtcLean.Impl.ISA.RV64.VerifyBackupShapeReject

/-!
  # The RV64 helper publishes an unsupported key as false

  Checked claims:
  * The key-length branch returns false before the digest call.
  * The original interpreter frame, witness and optional copy survive both returns.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Scan (Framed)
open VerifyWitness (sp away)
open VerifySequencePool (permissions)
open Verify
open BtcLean.Script (Flags)
open KeyHash (HandlerHistory Compared PairRemoved AfterPair Decided AtCompare)

set_option maxRecDepth 65536

variable {m heap : Memory} {s t u v w z out call reply result : State}
  {sig hash left right : List UInt8} {flags : Flags} {signature key : Script.Token}
  {array ptr address fresh : Word} {method : UInt8} {a b q first site : State}

open KeyHash (deleteFrame)
open Core.Legacy (image)
open BtcLean.Secp256k1

variable {tx : Tx} {i : Nat} {coin : Coin} {input : TxIn} {coins : List Coin}
  {block : BtcLean.Block}

open Core.SecpParse (Faithful LaxFields)
open KeyHash (AtEncoding CheckerRelease HelperReturned FramedResult HashPost CheckerResumed)
open KeyHash.Lax
variable {x y p entry final : State} {ok empty : Bool} {digest : Hash256}
  {encode : Point → Vector UInt8 64} {compact : Nat → Nat → Vector UInt8 64}
  {pad skip : Nat}

open Core.SequencePool (headers)
open BtcLean.Impl.ISA.SpendImages
variable {yes : Bool} {raw : State}

open BtcLean.Impl.ISA.EvalImages
open KeyHash (FullReads)
variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The actual checker returns zero and the helper passes its result
through the original locking frame to the interpreter. -/
structure ShapeResult (flags : Flags) (hash left right : List UInt8) (ptr address array : Word)
    (s first site v : State) (empty : Bool) (final : State) : Prop where
  /-- Encoding admitted the signature and dispatched to this exact checker. -/
  entered : KeyHash.Bip66.EnteredChecker flags hash left right ptr address array
    first.regs site v
  /-- The caller sees zero at the checker return before the helper returns. -/
  trace : ∃ u, Returns permissions v (· = u) ∧ u.pc = coreRV64EvalCheckSigBase + 530 ∧
    u.regs 10 = 0 ∧ KeyHash.HelperReturned false first u final
  /-- The returned Boolean occupies the original handler's decision slot. -/
  state : FramedResult hash left right ptr address array false final (lockingFrame flags s final)
  /-- Both saved register sets and the optional backup remain valid. -/
  caller : ReturnState flags left right s final.mem
  /-- The installed witness pointers still belong to the selected input. -/
  view : WitnessView permissions final.mem 0x4900 empty

/-- The short checker path requires no digest or parser contract.
It produces a false item for every admitted encoding response. -/
theorem HashEntry.shapeResult (h : HashEntry flags sig hash signature key ptr address
    array fresh s t)
    (seq : Spend.PushSequence sig [signature, key])
    (pub : Published flags hash signature.data key.data ptr address array fresh s t out w)
    (enc : AtEncoding hash signature.data key.data ptr address array z first site
      (lockingFrame flags s w))
    (entered : KeyHash.Bip66.EnteredChecker flags hash signature.data key.data ptr address
      array first.regs site v)
    (size : hash.length = 20) (bad : ¬ Spend.HasKeyShape key.data)
    (view : WitnessView permissions z.mem 0x4900 empty) :
    ∃ final, ShapeResult flags hash signature.data key.data ptr address array
      s first site v empty final := by
  obtain ⟨pos, kb⟩ := seq.bounds key (by simp)
  have sa := (seq.bounds signature (by simp)).2
  obtain ⟨pre, u, path, decoded, step, pc, zero, keep, live, one, frame, inputs⟩ :=
    rejectShape entered size pos kb bad
  obtain ⟨origin, reads, fixed⟩ := enc.preserved sa
  obtain ⟨_, accepted, _, mem, more⟩ := entered.path
  have before : KeyHash.HelperReads first.mem v.mem :=
    mem.symm ▸ nestedHelper reads accepted.writes
  have full : FullReads first.mem u.mem := by
    have after := nestedHelper before (KeyHash.checkerInside frame)
    exact fun _ _ gap buf => after _ _ (gap.storeField 1056 576 (by decide)) buf
  have saved : WitnessView permissions first.mem 0x4900 empty := by
    refine ⟨view.1, view.2.1, ?_⟩
    rw [origin.mem, KeyHash.sigMemory_read _ (away (by decide)) (away (by decide)),
      KeyHash.sigMemory_read (a := 0x4900 + 8) _ (away (by decide)) (away (by decide))]
    exact view.2.2
  obtain ⟨_, _, _, previous, _⟩ := origin.active.caller
  have caller := h.returnState (v := first) seq pub previous.2
  obtain ⟨final, ret⟩ := KeyHash.finishHelperWith (ctx := lockingFrame flags s w)
    false (noNullFail flags) origin size pc live one zero
    (((fixed.trans accepted.globals).trans more).trans (.of_restored keep)) inputs
  have current := caller.onResult sa kb saved full ret
  refine ⟨final, entered, ⟨u, ⟨pre, u, path, decoded, step, rfl⟩, pc, zero, ret⟩,
    ret.resumeAt (dst := lockingFrame flags s final) origin pos
      (ret.resultReads origin full) rfl rfl ?_ inputs, current.1, current.2⟩
  intro r prior
  exact ⟨prior.1, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
