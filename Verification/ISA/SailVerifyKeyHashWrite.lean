import SailVerifyKeyHashFill

/-!
  # The paired RV64 call that consumes the copied key

  VerifyScript reaches the same linked constructor, returns to
  the interpreter and enters SHA-256 Write with the original key.
  The last instruction here is the call. The hash service has
  not returned any bytes.

  Checked claims:
  * The 20-byte allocation and tail fill use the original pool.
  * The constructor and Write entry pair on the same installed
    images. The reached receiver holds SHA-256's initial state.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.SpendImages
open VerifySequencePool (Images permissions respond)
open VerifySequenceFixture (live regs)
open VerifyWitness (fill sp)
open VerifySplitFixture (memory)
open VerifySplitFixture.KeyHash
open CoreSequence (Across PairedPath PairedRun checked paired)

set_option maxRecDepth 65536

variable [Core.CallerMemory (BitVec 64)]

/-- The public path reaches the same allocator, resolved fill and
constructor as the actual call with the copied key. -/
def PairedWrite (sig hash signature key : List UInt8) (ptr address array fresh : Word)
    (x : State) : Prop :=
  Writing sig hash signature key ptr address array fresh x ∧
    Loaded permissions Images x.mem ∧
    ∃ t call out back u v w,
      Prefix sig hash signature key ptr address array fresh t ∧
      ConstructorAt sig hash signature key ptr address array fresh t call out back u v ∧
      PairedPath t call ∧ CoreSequence.External call out ∧ TailPath out back ∧
      PairedPath back v ∧ Initialized v w ∧ PairedPath v w ∧ PairedPath w x

/-- Every verified Write entry pairs with Sail through the actual
constructor, its return and the call using the top key. -/
theorem liftWrite {sig hash signature key : List UInt8} {ptr address array fresh : Word}
    {x : State} (size : hash.length = 20)
    (request : Writing sig hash signature key ptr address array fresh x) :
    PairedWrite sig hash signature key ptr address array fresh x := by
  obtain ⟨t, call, out, back, u, v, w, ctor, init, final, _⟩ := request.prior
  have ready := ctor.1
  obtain ⟨origin, path, target, _, _, _, _, reply, _⟩ := ready.1
  have prior := enter size origin
  have service : CoreSequence.External call out := ⟨reply, .inl target⟩
  obtain ⟨atCall, toCall⟩ := paired prior.2.1 (checked path)
  have after := (paired atCall (t := out) (.single (.inr service))).1
  obtain ⟨cleared, image⟩ := tailPath after ready.2.1
  obtain ⟨loaded, fromFill⟩ := paired image (checked (ready.2.2.1.1.trans ctor.2.1.1))
  obtain ⟨returned, through⟩ := paired loaded (checked init.1)
  obtain ⟨last, writing⟩ := paired returned (checked final)
  exact ⟨request, last, t, call, out, back, u, v, w, prior, ctor, toCall service.even,
    service, cleared, fromFill (by rw [ctor.2.1.2.1]; decide), init,
    through (by rw [init.2.1]; decide), writing (by rw [request.target]; decide)⟩

/-- Two actual unlocking pushes and a 20-byte locking commitment
supply a paired path to the first key-hash Write call. -/
theorem reach {input : TxIn} {coin : Coin} {signature key : Script.Token} {hash : List UInt8}
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) :
    ∃ ptr address array fresh x, PairedWrite input.scriptSig.code.val hash
      signature.data key.data ptr address array fresh x := by
  obtain ⟨ptr, address, array, fresh, x, request⟩ := callWrite seq pk size
  exact ⟨ptr, address, array, fresh, x, liftWrite size request⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.liftWrite
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.reach

end BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash
