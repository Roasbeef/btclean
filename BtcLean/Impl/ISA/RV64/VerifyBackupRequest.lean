import BtcLean.Impl.ISA.RV64.VerifyBackupItem

/-!
  # RV64 backup allocation at the linked operator new entry

  The allocation service returns to the link supplied by the
  measured call. Its response leaves the entire memory intact.

  Checked claims:
  * A reached request with a concrete response yields a checked allocation trace.
  * The payload request reaches the right size, buffer and continuation.
  * Clearing the destination header preserves the original bytes.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open VerifyWitness (sp allocate)
open VerifySequencePool (permissions respond)

set_option maxRecDepth 65536

open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open Verify

variable {r : Nat → Word} {m heap : Memory} {s t : State}
  {slot src buf a : Word} {xs : List UInt8} {n : Nat}

/-- A backup allocation records its exact arguments, immutable memory
and the checked route to the mapped operator new entry. -/
def ViaBackupNew (link size ptr : Word) (s t : State) : Prop :=
  Eval.Numeric.ViaNew permissions (fun _ => True) backupReply
    coreRV64OperatorNewBase link sp size ptr s t

/-- A response to a reached call at the loaded entry returns the
requested pointer without changing the other registers or memory. -/
theorem backupAllocation {link size ptr : Word} (code : BackupCode s.mem)
    (path : CheckedTrace permissions s t) (pc : t.pc = coreRV64OperatorNewBase)
    (top : t.regs 2 = sp) (ret : t.regs 1 = link) (arg : t.regs 10 = size)
    (reply : backupReply t = some (allocate t ptr)) :
    ViaBackupNew link size ptr s (allocate t ptr) :=
  ⟨t, allocate t ptr, path, pc, pc.symm ▸ path.mapped code.allocator code.entry.2,
    pc.symm ▸ code.entry, top, ret, arg, reply, VerifyPairExample.allocated _ _ _, rfl, .refl⟩

/-- Starting with a valid source slot, the loop clears the new header
and obtains the corresponding buffer, preserving the live verifier
registers, both cursors and every read outside the header. -/
theorem backupRequest (code : BackupCode s.mem)
    (pc : s.pc = coreRV64VerifyScriptBase + 834) (live : Live r sp 0x6028 s.regs)
    (dst : BackupSlot (s.regs 21)) (item : BackupItem s.mem (s.regs 22) buf xs) :
    ∃ t, ViaBackupNew (coreRV64VerifyScriptBase + 772) (word xs.length)
        (buffer (s.regs 21)) s t ∧
      t.pc = coreRV64VerifyScriptBase + 772 ∧ Live r sp 0x6028 t.regs ∧
      t.regs 10 = buffer (s.regs 21) ∧ t.regs 25 = word xs.length ∧
      (∀ j, j ∈ [18, 21, 22, 26, 27] → t.regs j = s.regs j) ∧
      Framed s.mem t.mem (s.regs 21) 24 := by
  obtain ⟨call, path, target, link, arg, held, len, keep, _, change⟩ :=
    requestCopyPayload code.text dst.safe.1 item.read item.align dst.write.1 dst.write.2 live
      item.pos item.bound item.holds.1.1 item.holds.1.2.1 code.ex
  rw [← pc] at path
  have site : call.pc = coreRV64OperatorNewBase := target
  have choice : BackupSlot (call.regs 21) := (keep 21 (by decide)).symm ▸ dst
  have answer := bufferReply site held.1 link arg choice item.pos item.bound
  rw [keep 21 (by decide)] at answer
  have trace := backupAllocation code path site held.1 link arg answer
  have abi := VerifyPairExample.allocated (fun _ => True) call (buffer (s.regs 21))
  refine ⟨_, trace, link, held.resumed abi, rfl, (abi.2.1 25 (by decide)).trans len, ?_, change⟩
  intro j hj
  exact (abi.2.1 j (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj ⊢
    omega)).trans (keep j hj)

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
