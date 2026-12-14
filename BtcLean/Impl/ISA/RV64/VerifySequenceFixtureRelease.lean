import BtcLean.Impl.ISA.RV64.VerifySequenceFixtureStack
import BtcLean.Impl.ISA.Spend.SequenceAgreement
import BtcLean.Impl.ISA.Spend.PushLimitAgreement

/-!
  # Caller storage at the RV64 VerifyScript return

  The release loop walks the occupied slots in order. Its final
  sized delete uses the entire capacity, including any spare slots.

  Checked claims:
  * The same linked delete responder preserves all still-live storage
    for every payload and the final header array.
  * The reader's frame is separate from the script bytes.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySequenceFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open EngineWitness (interval separate Segment)
open Verify
open VerifyWitness (sp low fill away)
open VerifySequencePool (permissions respond fills atDelete)
open Tokenizer (word)

set_option maxRecDepth 16384

private theorem release (keep : Word → Prop) (link ptr size : Word) (s : State) :
    DeleteResponse permissions keep respond coreRV64VerifyScriptBase sp link ptr size s := by
  intro call req
  obtain ⟨_, ⟨pc, _⟩, _⟩ := req
  exact ⟨⟨call.regs 1, call.regs, call.mem⟩, atDelete pc, rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-- All reached sized deletes have an ABI-preserving reply, including
the final array release at its full capacity. -/
theorem releases (array : Word) (capacity : Nat) (items : StackItems.Items) (s : State) :
    StackReleases permissions live respond coreRV64VerifyScriptBase sp array capacity items s := by
  induction items generalizing s with
  | nil => exact fun _ => release _ _ _ _ _
  | cons item rest ih =>
    obtain ⟨ptr, bytes⟩ := item
    exact ⟨fun _ => release _ _ _ _ _, fun t _ _ => ih t⟩

/-- The nested reader can access the entire protected script
without touching the verifier's stack. -/
theorem range {bytes : List UInt8} (small : bytes.length ≤ 10000) :
    DisjointRead low 144 0x10000 bytes.length ∧
      Span permissions.readable 0x10000 bytes.length ∧ Span live 0x10000 bytes.length := by
  refine ⟨away ?_, readable ?_, kept ?_⟩
  all_goals
    rw [show (0x10000 : Word).toNat = 0x10000 by decide]
    first | omega | exact ⟨by decide, by omega, .inl (by decide)⟩

end BtcLean.Impl.ISA.RV64.VerifySequenceFixture
