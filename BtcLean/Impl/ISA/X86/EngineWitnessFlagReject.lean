import BtcLean.Impl.ISA.X86.EngineWitnessFlagEqual

/-!
  # The flagged x86-64 hash mismatch reaches the public Execute return

  The comparison's actual Boolean selects the verification branch.
  The error construction services may use independent scratch. Each
  return uses the caller's saved link.

  Checked claims:
  * A mismatch after an empty signature returns error 21.
  * The original caller receives error 21 with its full message.
  * The fixed fields and live caller memory survive the entire path.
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

/-- The measured mismatch returns from Execute at the actual caller
with a nonnil error and the original engine fields. -/
structure Mismatch (m : Memory) (sig hash : List UInt8) (signature key : Script.Token)
    (s z : State) (left right : Memory) (final : State) : Prop where
  /-- The tested bit, two runtime services and public return share one path. -/
  path : ∃ a b c d e y result, ComparedHash m sig hash signature key s z a b c d e ∧
    VerifiedEqual m sig hash signature key e y left right ∧
    EqualReturns y result ∧ EqualRejected m result final
  /-- The actual Go error interface reports rejection. -/
  verdict : (final.regs 0 == 0) = false
  /-- The fixed engine fields are unchanged from the constructor. -/
  fixed : LockFields (window 0) (window 1) s.mem final.mem
  /-- The live caller memory outside the allocated frame is unchanged. -/
  kept : Core.Heap.Preserved live old 296 m final.mem

/-- A mismatch returns EQUALVERIFY error 21 for any scratch image
whether or not the first signature push was OP_0. -/
theorem ComparedHash.rejectInitial
    (test : ComparedHash m sig hash signature key s z a b c d e)
    (ok : Segment.Installed m (DigestLayout.parts i count sig (Script.payToPubKeyHashScript hash)))
    (seq : InitialPushSequence sig [signature, key]) (different : Hash160.hash160 key.data ≠ hash)
    (left right : Memory) :
    ∃ final, Mismatch m sig hash signature key s z left right final := by
  obtain ⟨y, result, done, back, fixed⟩ := test.leaveInitial ok seq left right
  obtain ⟨final, rejected⟩ :=
    back.reject done different (DigestLayout.executeCodeIn ok) (DigestLayout.dropCodeIn ok)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, verdict, _, _, _, unchanged, kept⟩ := id rejected
  refine ⟨final, ⟨a, b, c, d, e, y, result, test, done, back, rejected⟩, verdict, ?_, kept⟩
  rw [unchanged]
  exact fixed

/-- A mismatch returns to the original Execute caller with error 21
for arbitrary scratch contents in both error construction services. -/
theorem ComparedHash.reject (test : ComparedHash m sig hash signature key s z a b c d e)
    (ok : Segment.Installed m (DigestLayout.parts i count sig (Script.payToPubKeyHashScript hash)))
    (seq : PushSequence sig [signature, key]) (different : Hash160.hash160 key.data ≠ hash)
    (left right : Memory) :
    ∃ final, Mismatch m sig hash signature key s z left right final := by
  exact ComparedHash.rejectInitial test ok (.inl seq) different left right

end BtcLean.Impl.ISA.X86.EngineWitness.WithWitness
