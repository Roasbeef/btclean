import SailVerifyKeyHashOperands

/-!
  # Paired comparison for the two-push key-hash template

  A continuation may use the measured equality bit and the actual
  two-item stack after both releases. A witness instantiates the
  four scratch choices and a legal comparison response.

  Checked claims:
  * The template reaches the comparison on both matching and
    mismatching keys. Every admitted reply yields the same bit.
  * The paired continuation always has a reached state.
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
variable {sig hash signature key : List UInt8}
  {P Q : Word → Word → Word → Word → State → State → Prop}

/-- Extend every paired comparison response using the actual final
state and the image and register facts proved at that state. -/
theorem ThroughOperands.extend (run : ThroughOperands sig hash signature key P)
    (step : ∀ ptr address array fresh out last,
      Loaded permissions Images last.mem →
      last.regs 8 = (if Hash160.hash160 key = hash then 1 else 0) →
      P ptr address array fresh out last → Q ptr address array fresh out last) :
    ThroughOperands sig hash signature key Q := by
  apply ThroughHash.extend run
  rintro ptr address array fresh x out _ _
    ⟨z, call, push, trace, req, pair, left, right, possible, next⟩
  refine ⟨z, call, push, trace, req, pair, left, right, possible, fun t reply => ?_⟩
  obtain ⟨last, removed, path, images, bit, more⟩ := next t reply
  exact ⟨last, removed, path, images, bit, step _ _ _ _ _ _ images bit more⟩

/-- One concrete paired execution connects the key-hash request,
all four replies, the comparison and both operand releases. -/
def Observed (sig hash signature key : List UInt8) (ptr address array fresh : Word)
    (x out last : State) : Prop :=
  PairedWrite sig hash signature key ptr address array fresh x ∧
    ∃ one two three fourth z v w u t,
      Finalizing sig hash signature key ptr address array fresh one x z ∧
      PairedPath (afterWrite one x) z ∧
      RipemdWriting sig hash signature key ptr address array fresh one two x z v w u ∧
      PairedPath (afterFinalize two z) v ∧ PairedPath v w ∧ PairedPath w u ∧
      RipemdFinalizing sig hash signature key ptr address array fresh one two three x z v w u t ∧
      PairedPath (ripemdWritten three u) t ∧ out = ripemdFinalized fourth t ∧
      Hashed signature key ptr address array fresh out ∧
      ∃ operand call reply,
        PushedCommitment hash signature key ptr address array fresh out operand ∧
        CheckedTrace permissions operand call ∧
        AtCompare hash signature key ptr address array call ∧
        PairedPath out call ∧ Memcmp.Reply 20 call reply ∧
        Removed hash signature key ptr address array reply last ∧ PairedPath reply last

/-- The actual reached Write and a legal comparison reply witness a
post-release state with the measured equality bit and continuation. -/
theorem ThroughOperands.witness (run : ThroughOperands sig hash signature key P) :
    ∃ ptr address array fresh x out last,
      Observed sig hash signature key ptr address array fresh x out last ∧
      last.pc = coreRV64EvalScriptBase + 6270 ∧ Loaded permissions Images last.mem ∧
      last.regs 8 = (if Hash160.hash160 key = hash then 1 else 0) ∧
      P ptr address array fresh out last := by
  let scratch : Memory := fun _ => 0
  obtain ⟨ptr, address, array, fresh, x, start, _, first⟩ := run
  obtain ⟨z, fin, shaRun, second⟩ := first scratch
  obtain ⟨v, w, u, write, entry, ctor, invoke, _, third⟩ := second scratch
  obtain ⟨t, done, ripeRun, fourth⟩ := third scratch
  obtain ⟨hashed, _, _, operand, call, push, trace, req, pair, _, _, ⟨back, reply⟩, next⟩ :=
    fourth scratch
  obtain ⟨last, removed, releases, images, bit, rest⟩ := next back reply
  exact ⟨ptr, address, array, fresh, x, ripemdFinalized scratch t, last,
    ⟨start, scratch, scratch, scratch, scratch, z, v, w, u, t, fin, shaRun, write, entry,
      ctor, invoke, done, ripeRun, rfl, hashed, operand, call, back, push, trace, req,
      pair, reply, removed, releases⟩, removed.2.1.1, images, bit, rest⟩

/-- Two unlocking pushes paired with any 20-byte commitment
reach the comparison and release both operands on every reply. -/
theorem equality {input : TxIn} {coin : Coin} {sigToken keyToken : Script.Token}
    (seq : Spend.PushSequence input.scriptSig.code.val [sigToken, keyToken])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) :
    ThroughOperands input.scriptSig.code.val hash sigToken.data keyToken.data
      (fun _ _ _ _ _ _ => True) :=
  liftOperands size (afterOperands seq pk size)

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.ThroughOperands.extend
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.ThroughOperands.witness
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash.equality

end BtcLean.Impl.ISA.RV64.SailCheck.CoreKeyHash
