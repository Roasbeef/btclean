import BtcLean.Impl.ISA.RV64.EngineWitnessFlagEqual

/-!
  # The flagged RV64 hash mismatch reaches the public Execute return

  A mismatch determines the actual verification branch. Its two
  runtime services can use independent scratch. The handler,
  dispatcher, Step, loop and wrapper epilogues return the same error.

  Checked claims:
  * The original caller receives error 21 with its full message.
  * The fixed fields and live caller memory survive the entire path.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness

open BtcLean.Impl.Btcd.RiscV (Memory State)
open Spend SpendImages Tokenizer
open RV64.NewEngine RV64.Execute
open KeyHash

set_option maxRecDepth 65536

variable {i count : Nat} {sig hash : List UInt8} {signature key : Script.Token}
  {m : Memory} {s z a b c d e : State} {flags : Script.Flags}

/-- The measured mismatch returns from Execute at the actual caller
with a nonnil error and the original engine fields. -/
structure Mismatch (m : Memory) (flags : Script.Flags) (i : Nat)
    (sig hash : List UInt8) (signature key : Script.Token) (s z : State)
    (left right : Memory) (final : State) : Prop where
  /-- The tested bit, two runtime services and public return share one path. -/
  path : ∃ a b c d e y result, ComparedHash m flags i sig hash signature key s z a b c d e ∧
    VerifiedEqual m sig hash signature key b c d e y left right ∧
    EqualReturns y result ∧ EqualRejected m result final
  /-- The actual Go error interface reports rejection. -/
  verdict : (final.regs 10 == 0) = false
  /-- The fixed engine fields are unchanged from the constructor. -/
  fixed : LockFields (window 0) (window 1) s.mem final.mem
  /-- The live caller memory outside the allocated frame is unchanged. -/
  kept : Core.Heap.Preserved live old 296 m final.mem

/-- A mismatch returns to the original Execute caller with error 21
for arbitrary scratch contents in both error construction services. -/
theorem ComparedHash.reject (test : ComparedHash m flags i sig hash signature key s z a b c d e)
    (ok : Segment.Installed m (DigestLayout.parts i count sig (Script.payToPubKeyHashScript hash)))
    (different : Hash160.hash160 key.data ≠ hash) (left right : Memory) :
    ∃ final, Mismatch m flags i sig hash signature key s z left right final := by
  obtain ⟨y, result, done, back, fixed⟩ := test.leave ok left right
  obtain ⟨final, rejected⟩ :=
    back.reject done different (execution ok) (Segment.Installed.mapped (i := 55) ok rfl)
  obtain ⟨_, _, _, _, _, _, verdict, _, _, _, unchanged, kept⟩ := id rejected
  refine ⟨final, ⟨a, b, c, d, e, y, result, test, done, back, rejected⟩, verdict, ?_, kept⟩
  rw [unchanged]
  exact fixed

end BtcLean.Impl.ISA.RV64.EngineWitness.WithWitness
