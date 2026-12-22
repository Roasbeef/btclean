import BtcLean.Impl.ISA.RV64.VerifyBackupMethodWeight
import BtcLean.Impl.ISA.RV64.VerifyBackupMethodRelease

/-!
  # The saved RV64 caller after signature verification

  Both signature outcomes return to the last instruction of the
  locking interpreter's CHECKSIG handler. The only new value in its
  live frame is the decision. The saved stack and witness are still
  the ones selected before the checker ran.

  Checked claims:
  * The return uses the original method and helper frames.
  * Both the saved stack and the input's witness view remain available.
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

open KeyHash (AtEncoding CheckerRelease HelperReturned FramedResult HashPost CheckerResumed)
variable {x y p entry final : State} {ok empty : Bool} {digest : Hash256}
  {encode : Point → Vector UInt8 64} {compact : Nat → Nat → Vector UInt8 64}
  {pad skip : Nat}

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The checker and helper returned to the original stack with this
decision and the original witness cursor pair. -/
structure MethodResult (flags : Flags) (hash left right : List UInt8) (ptr address array : Word)
    (s first v y : State) (empty ok : Bool) (final : State) : Prop where
  /-- The actual reply passes through the sized delete and both returns. -/
  trace : ∃ u, CheckerRelease left.length v.regs y u ∧ HelperReturned ok first u final
  /-- The active frame contains both original operands and the decision byte. -/
  state : FramedResult hash left right ptr address array ok final (lockingFrame flags s final)
  /-- Both saved register sets and the conditional backup are still live. -/
  caller : ReturnState flags left right s final.mem
  /-- The original witness cursor comparison is still readable. -/
  view : WitnessView permissions final.mem 0x4900 empty

/-- The result returned by the verifier is the byte read by the original
handler. Both enclosing callers retain their return state. -/
theorem HashEntry.methodResult
    (h : HashEntry flags sig hash signature key ptr address array fresh s t)
    (seq : Spend.PushSequence sig [signature, key])
    (pub : Published flags hash signature.data key.data ptr address array fresh s t out w)
    (enc : AtEncoding hash signature.data key.data ptr address array z first site
      (lockingFrame flags s w))
    (request : MethodHash flags tx i coin hash signature.data key.data ptr address array
      first site v method q)
    (writes : KeyHash.LegacyWriter.ResultWrites q.mem x.mem)
    (start : CheckerResumed hash signature.data key.data ptr address array
      first.regs v.regs digest x)
    (parse : KeyHash.AtPubParse key.data x entry p) (size : hash.length = 20)
    (pc : y.pc = EvalImages.coreRV64CheckECDSASignatureBase + 342)
    (restored : GetOp.Restored entry.regs y.regs) (frame : KeyHash.PubWrites x.mem y.mem)
    (ok : Bool) (value : y.regs 10 = if ok then 1 else 0) :
    ∃ final, MethodResult flags hash signature.data key.data ptr address array s first v y
        (tx.inputWitness i).isEmpty ok final := by
  obtain ⟨pos, bound⟩ := seq.bounds signature (by simp)
  obtain ⟨a, b, grant, copy, hashCall⟩ := request.path
  obtain ⟨origin, saved, _⟩ := methodFrame enc request.entered grant copy hashCall bound
  obtain ⟨_, _, _, previous, _⟩ := origin.active.caller
  have caller := h.returnState (v := first) seq pub previous.2
  have before : WitnessView permissions first.mem 0x4900 (tx.inputWitness i).isEmpty := by
    refine ⟨request.view.1, request.view.2.1, ?_⟩
    have seen := request.view.2.2
    rw [saved _ _ (away (by decide)) (away (by decide)),
      saved (0x4900 + 8) 8 (away (by decide)) (away (by decide))] at seen
    exact seen
  obtain ⟨u, final, release, ret, read, state⟩ :=
    methodRelease enc request.entered grant copy hashCall writes start parse size pos bound pc
      restored frame ok value
  have kept := caller.onResult bound (seq.bounds key (by simp)).2 before read ret
  exact ⟨final, ⟨u, release, ret⟩, state, kept.1, kept.2⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
