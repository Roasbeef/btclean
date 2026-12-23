import BtcLean.Impl.ISA.RV64.VerifyBackupReleases
import BtcLean.Impl.ISA.RV64.VerifyZeroKeyPool

/-!
  # RV64 verifier cleanup with the empty-key allocator

  Checked claims:
  * Saved and main stack deletes keep the original response and ABI.
  * The destructor has an answer for each reached release in order.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.SpendImages
open VerifyWitness (sp)
open VerifySequencePool (permissions atDelete)
open VerifySequenceFixture (live)
open Verify

set_option maxRecDepth 65536

variable {s t call : State} {r : Nat → Word} {verdict link ptr count : Word}

/-- A checked sized delete at the verifier has the same response
under the allocator used for the digest. -/
theorem resumeZeroKeyDelete
    (env : Cleanup permissions live coreRV64VerifyScriptBase sp 0x6028 0xc0ffee r s.mem)
    (path : CheckedTrace permissions s call)
    (args : DeleteAt coreRV64VerifyScriptBase link ptr count s.mem call)
    (top : call.regs 2 = sp) (nz : ptr ≠ 0) :
    ViaDelete permissions live zeroKeyReply coreRV64VerifyScriptBase sp link ptr count s
      ⟨coreRV64VerifyScriptBase + link, call.regs, s.mem⟩ := by
  obtain ⟨c, req, answer, regs⟩ := resumeDelete env path args top nz
  exact ⟨c, req, zeroKeyReply_of_pc (by rw [req.2.1.1]; decide) answer, regs⟩

private theorem release (keep : Word → Prop) (link ptr size : Word) (s : State) :
    DeleteResponse permissions keep zeroKeyReply coreRV64VerifyScriptBase sp link ptr size s := by
  intro call req
  have pc := req.2.1.1
  exact ⟨⟨call.regs 1, call.regs, call.mem⟩, zeroKeyReply_of_pc (by rw [pc]; decide)
    (atDelete pc), rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-- The common service answers each reached release and the final
delete of the array at its full capacity. -/
theorem zeroKeyReleases (array : Word) (capacity : Nat) (items : StackItems.Items) (s : State) :
    StackReleases permissions live zeroKeyReply coreRV64VerifyScriptBase sp array capacity
      items s := by
  induction items generalizing s with
  | nil => exact fun _ => release _ _ _ _ _
  | cons item rest ih =>
    obtain ⟨ptr, bytes⟩ := item
    exact ⟨fun _ => release _ _ _ _ _, fun t _ _ => ih t⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
