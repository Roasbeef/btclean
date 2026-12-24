import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterFinalReply

/-!
  # The two linked RV64 Finalize calls

  The first site reloads the context from x20. The second
  uses the actual receiver pointer returned by the intermediate
  Write. Both take the same result address from x8.

  Checked claims:
  * The first call points back to the Reset setup at +766.
  * The last call returns directly to the common epilogue at +788.
  * Each enters the loaded Finalize with the measured receiver.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access readable writable executable imageIndex)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)
open Core.Legacy (transaction HeaderAt caller)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {s t u v w : State}
variable {bytes script : List UInt8} {ret : Word} {entry : State} {body : TxBody}
open BtcLean.Sha256
open BtcLean.Impl.ISA.SpendImages
open VerifySequencePool (respond)
open VerifyWitness (fill)


private theorem unchanged {j d : Nat} {value : Word} (ne : j ≠ d) :
    put r d value j = r j := by simp [put_apply, ne]

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The first Finalize uses the saved receiver and result and sets
the return link to the Reset setup. -/
theorem DigestFrame.firstCall (h : DigestFrame entry s)
    (image : ScriptImage script entry.mem) (size : script.length ≤ 10000)
    (pc : s.pc = coreRV64SignatureHashBase + 758)
    (stream : Core.Sha.Buffered s.mem context bytes) (fits : bytes.length < 2 ^ 61) :
    CheckedArrives permissions s fun t =>
      DigestFrame entry t ∧ FinalRequest bytes (coreRV64SignatureHashBase + 766) t := by
  obtain ⟨mapped, ex⟩ := (h.writes.image image).signatureHash size
  have assemble {t : State} (live : DigestFrame entry t) (mem : t.mem = s.mem)
      (target : t.pc = coreRV64Sha256FinalizeBase)
      (link : t.regs 1 = coreRV64SignatureHashBase + 766)
      (ctx : t.regs 10 = context) (dst : t.regs 11 = hashResult) :
      DigestFrame entry t ∧ FinalRequest bytes (coreRV64SignatureHashBase + 766) t :=
    ⟨live, live.finalRequest image size target link ⟨by decide, ex.2.field 766 2 (by decide)⟩
      ctx dst fits (by rw [mem]; exact stream)⟩
  conv => lhs; rw [show s = ⟨coreRV64SignatureHashBase + 758, s.regs, s.mem⟩ by rw [← pc]]
  rv_window mapped ex
  refine ⟨_, .refl, assemble (h.same ?_ rfl) rfl rfl rfl h.args.2 h.args.1⟩
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  simp (disch := omega) only [unchanged]

/-- The second Finalize consumes the actual receiver returned in
x10 by Write and names the signing epilogue as its return link. -/
theorem DigestFrame.lastCall (h : DigestFrame entry s)
    (image : ScriptImage script entry.mem) (size : script.length ≤ 10000)
    (pc : s.pc = coreRV64SignatureHashBase + 782) (ctx : s.regs 10 = context)
    (stream : Core.Sha.Buffered s.mem context (sha256 bytes)) :
    CheckedArrives permissions s fun t =>
      DigestFrame entry t ∧ FinalRequest (sha256 bytes) (coreRV64SignatureHashBase + 788) t := by
  obtain ⟨mapped, ex⟩ := (h.writes.image image).signatureHash size
  have assemble {t : State} (live : DigestFrame entry t) (mem : t.mem = s.mem)
      (target : t.pc = coreRV64Sha256FinalizeBase)
      (link : t.regs 1 = coreRV64SignatureHashBase + 788)
      (receiver : t.regs 10 = context) (dst : t.regs 11 = hashResult) :
      DigestFrame entry t ∧ FinalRequest (sha256 bytes) (coreRV64SignatureHashBase + 788) t :=
    ⟨live, live.finalRequest image size target link ⟨by decide, ex.2.field 788 2 (by decide)⟩
      receiver dst (by rw [sha256_length]; decide) (by rw [mem]; exact stream)⟩
  conv => lhs; rw [show s = ⟨coreRV64SignatureHashBase + 782, s.regs, s.mem⟩ by rw [← pc]]
  rv_window mapped ex
  refine ⟨_, .refl, assemble (h.same ?_ rfl) rfl rfl rfl ctx h.args.1⟩
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  simp (disch := omega) only [unchanged]

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter
