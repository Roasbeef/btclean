import BtcLean.Impl.ISA.X86.EngineWitnessFlagReject
import BtcLean.Impl.ISA.Spend.KeyHashPushes
import BtcLean.Impl.ISA.X86.EngineWitnessPushEqual

/-!
  # EQUALVERIFY rejects a mismatch on x86-64

  Checked claims:
  * A mismatch returns EQUALVERIFY error 21 for any scratch image whether or not the first
    signature push was empty.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory)
open Spend SpendImages Tokenizer
open RV64.EngineWitness (Segment old live window)
open X86.NewEngine X86.Execute
open KeyHash

set_option maxRecDepth 65536

variable {i count : Nat} {sig hash : List UInt8} {signature key : Script.Token}
  {m : Memory} {s z a b c d e : State}

/-- A mismatch returns EQUALVERIFY error 21 for any scratch image
whether or not the first signature push was empty. -/
theorem ComparedHash.rejectForPushes
    (test : ComparedHash m sig hash signature key s z a b c d e)
    (ok : Segment.Installed m (DigestLayout.parts i count sig (Script.payToPubKeyHashScript hash)))
    (seq : KeyHashPushes sig [signature, key]) (different : Hash160.hash160 key.data ≠ hash)
    (left right : Memory) :
    ∃ final, Mismatch m sig hash signature key s z left right final := by
  obtain ⟨y, result, done, back, fixed⟩ := test.leaveForPushes ok seq left right
  obtain ⟨final, rejected⟩ :=
    back.reject done different (DigestLayout.executeCodeIn ok) (DigestLayout.dropCodeIn ok)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, verdict, _, _, _, unchanged, kept⟩ := id rejected
  refine ⟨final, ⟨a, b, c, d, e, y, result, test, done, back, rejected⟩, verdict, ?_, kept⟩
  rw [unchanged]
  exact fixed

end BtcLean.Impl.ISA.X86.EngineWitness.WithWitness
