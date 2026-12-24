import BtcLean.Impl.ISA.RV64.VerifyKeyHashGrew
import BtcLean.Impl.ISA.RV64.VerifyKeyHashPayloadInput

/-!
  # The allocated header in the RV64 signature path

  Both service calls are justified from the stack layout of the
  selected input. Even the first allocated byte must be fresh.

  Checked claims:
  * The original pair reaches the growth return at every length from 28 to 520.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access imageIndex executable)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {n width : Nat}
  {ptr address array : Word} {script hash signature key : List UInt8}
  {s t u v w x y z b : State}

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The capacity branch calls the linked routine with the measured
request and returns with the new header in the reserved buffer. -/
def AtGrowth [room : StackRoom (BitVec 64)] (signature key : List UInt8) (ptr address array : Word)
    (b v w : State) : Prop :=
  BeforeBuffer ptr address array signature key ∧
  ∃ a, CheckedTrace permissions v a ∧ a.mem = v.mem ∧
    GrowthArgs b.regs ptr signature.length (Spend.signatureHeader signature).length
      (Script.pushEncoding signature).length a ∧
    Grew (retained ptr address array signature key) (Spend.signatureHeader signature).length
      (Spend.signatureCapacity (Script.pushEncoding signature).length) a w

/-- The header, stack guard and original layout establish the growth
callee's preconditions at the actual call site. -/
theorem AtCapacity.grown [room : StackRoom (BitVec 64)] (h : AtCapacity signature ptr b u v)
    (space : BeforeBuffer ptr address array signature key)
    (entered : AtInsert signature array b z)
    (head : AtHeader script signature array b y u)
    (size : script.length ≤ 10000) (long : 27 < signature.length)
    (bound : signature.length ≤ 520) :
    ∃ w, AtGrowth signature key ptr address array b v w := by
  obtain ⟨a, trace, args, mem⟩ := h.grow head size long bound
  have big := (Spend.signatureGrowth bound).mpr long
  have limit := Spend.signatureTotal bound
  obtain ⟨one, few⟩ := headerWidth bound
  obtain ⟨w, ret⟩ := args.complete ((head.image.trace h.trace).trace trace) size
    (by rw [mem, h.mem]; exact head.inlineBytes.1) (by rw [mem, h.mem]; exact head.guard entered)
    one few big limit (space.allocate big limit)
  exact ⟨w, space, a, trace, mem, args, ret⟩

/-- Every matching pair over the inline limit returns from growth
with a checked copy of its original header. -/
theorem reachSignatureGrowth {input : TxIn} {coin : Coin} {signature key : Script.Token}
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (matchKey : Hash160.hash160 key.data = hash)
    (long : 27 < signature.data.length) :
    CheckSigThrough input.scriptSig.code.val hash signature.data key.data
      (fun ptr address array s => ∃ t b z y u v w,
        AtSigCall hash signature.data key.data ptr address array s t ∧
        AtBuilder (keyHashScript hash) signature.data key.data ptr address array t b ∧
        AtInsert signature.data array b z ∧
        AtMarker (keyHashScript hash) signature.data key.data ptr address array b z y ∧
        AtHeader (keyHashScript hash) signature.data array b y u ∧
        AtCapacity signature.data ptr b u v ∧
        AtGrowth signature.data key.data ptr address array b v w) := by
  have bound := (seq.bounds signature (by simp)).2
  apply (reachSignatureCapacity seq pk size matchKey).withSpace bound (seq.bounds key (by simp)).2
  rintro ptr address array s space ⟨t, b, z, y, u, v, call, built, inserted, marked, head, branch⟩
  obtain ⟨w, grown⟩ := branch.grown space inserted head (keyHashSmall size) long bound
  exact ⟨t, b, z, y, u, v, w, call, built, inserted, marked, head, branch, grown⟩

/-- Every represented pair over the inline limit with a matching key
has a path through both calls to the growth return. -/
theorem existsSignatureGrowth {input : TxIn} {coin : Coin} {signature key : Script.Token}
    (seq : Spend.PushSequence input.scriptSig.code.val [signature, key])
    (pk : coin.output.scriptPubKey.code.val = Script.payToPubKeyHashScript hash)
    (size : hash.length = 20) (matchKey : Hash160.hash160 key.data = hash)
    (long : 27 < signature.data.length) :
    ∃ ptr address array s t b z y u v w,
      AtSigCall hash signature.data key.data ptr address array s t ∧
      AtBuilder (keyHashScript hash) signature.data key.data ptr address array t b ∧
      AtInsert signature.data array b z ∧
      AtMarker (keyHashScript hash) signature.data key.data ptr address array b z y ∧
      AtHeader (keyHashScript hash) signature.data array b y u ∧
      AtCapacity signature.data ptr b u v ∧
      AtGrowth signature.data key.data ptr address array b v w :=
  (reachSignatureGrowth seq pk size matchKey long).witness

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
