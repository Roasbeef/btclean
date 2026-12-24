import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterDigestFrame

/-!
  # The resolved fill of the RV64 signing digest

  The signing routine reloads the original destination and selects
  a 32-byte fill. The PLT stub reads the resolved slot and jumps to
  the same concrete fill service as the rest of the interpreter.

  Checked claims:
  * The checked load recovers the original result pointer.
  * The linked stub reaches the resolved service with all arguments.
  * The service clears just the writable result and returns at +758.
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


/-- The fill request points to the resolved function, the writable
result area and the actual instruction following the call. -/
def ClearRequest (s : State) : Prop :=
  s.pc = fill ∧ s.regs 1 = coreRV64SignatureHashBase + 758 ∧
    s.regs 10 = hashResult ∧ s.regs 11 = 0 ∧ s.regs 12 = 32 ∧
    Span permissions.writable (s.regs 10) 32 ∧ (s.regs 2).toNat % 16 = 0 ∧
    TextAccess permissions (s.regs 1) 2

/-- The shared service clears all 32 bytes and returns at the
saved link while preserving the incoming register file. -/
theorem ClearRequest.cleared (h : ClearRequest s) :
    respond s = some ⟨coreRV64SignatureHashBase + 758, s.regs, storeLE 32 s.mem hashResult 0⟩ := by
  obtain ⟨pc, link, dst, zero, width, _⟩ := h
  rw [respond, pc, ite_eq_right (by decide), ite_eq_left ⟨rfl, zero, Or.inl width⟩,
    link, width, dst]
  rfl

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- A signing frame with the original saves and receiver reaches
the measured fill request for its supplied result pointer. -/
theorem OutputLive.fillCallAt
    (base : s.regs 2 = hashFrame ∧ s.regs 3 = entry.regs 3 ∧ s.regs 4 = entry.regs 4)
    (ctx : s.regs 20 = context) (slots : HashSaved entry.regs s.mem)
    (writes : PubWrites entry.mem s.mem)
    (image : ScriptImage script entry.mem) (size : script.length ≤ 10000)
    (pc : s.pc = coreRV64SignatureHashBase + 740) (dest : entry.regs 10 = hashResult) :
    CheckedArrives permissions s fun t =>
      ClearRequest t ∧ DigestFrame entry t ∧ t.mem = s.mem := by
  have current := writes.image image
  obtain ⟨mapped, ex⟩ := current.signatureHash size
  have text : Text.Mapped coreRV64MemsetPLTBase coreRV64MemsetPLT s.mem :=
    current.mapped size (imageIndex coreRV64MemsetPLTBase) rfl (by decide +kernel)
  have exec := executable .memset (by decide +kernel)
  have cell : readLE s.mem coreRV64MemsetSlot 8 = fill := current.field size rfl (by decide)
  have stored := slots
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, slot, _⟩ := stored
  have top := base.1
  conv => lhs; rw [show s = ⟨coreRV64SignatureHashBase + 740, s.regs, s.mem⟩ by rw [← pc]]
  rv_window mapped ex
  rw [top, slot, dest]
  refine ⟨access (by decide), ?_⟩
  suffices arrive : ∀ r : Nat → Word, r 1 = coreRV64SignatureHashBase + 758 →
      r 2 = hashFrame → r 3 = entry.regs 3 → r 4 = entry.regs 4 →
      r 8 = hashResult → r 10 = hashResult → r 11 = 0 → r 12 = 32 → r 20 = context →
      CheckedArrives permissions ⟨coreRV64MemsetPLTBase, r, s.mem⟩ (fun t =>
        ClearRequest t ∧ DigestFrame entry t ∧ t.mem = s.mem) by
    exact arrive _ rfl top base.2.1 base.2.2 rfl rfl rfl rfl ctx
  intro r link stack gp tp dst arg zero width receiver
  obtain ⟨t, run, target, _, _, mem, keep⟩ := Memset.arrives (r := r) (bias := 0) text
    (access (by decide)) cell (by decide) exec
  have out := (keep 10 (by decide) (by decide)).trans arg
  have saved := (keep 1 (by decide) (by decide)).trans link
  have base := (keep 2 (by decide) (by decide)).trans stack
  refine ⟨t, run, ⟨target, saved, out, (keep 11 (by decide) (by decide)).trans zero,
    (keep 12 (by decide) (by decide)).trans width,
    by rw [out]; exact writable (by decide) (by decide),
    by rw [base]; decide, by rw [saved]; exact ⟨by decide, ex.2.field 758 2 (by decide)⟩⟩,
    ⟨⟨base, (keep 3 (by decide) (by decide)).trans gp, (keep 4 (by decide) (by decide)).trans tp⟩,
      ⟨(keep 8 (by decide) (by decide)).trans dst,
        (keep 20 (by decide) (by decide)).trans receiver⟩,
      by rw [mem]; exact slots, ?_⟩, mem⟩
  rw [mem]
  exact fun a n low _ => writes a n low

/-- The linked caller and import stub reach the resolved fill entry
with the saved result address in both x8 and x10. -/
theorem OutputLive.fillCall (h : OutputLive entry body bytes s)
    (image : ScriptImage script entry.mem) (size : script.length ≤ 10000)
    (pc : s.pc = coreRV64SignatureHashBase + 740) (dest : entry.regs 10 = hashResult) :
    CheckedArrives permissions s fun t =>
      ClearRequest t ∧ DigestFrame entry t ∧ t.mem = s.mem :=
  OutputLive.fillCallAt h.base h.args.2.1 h.saved h.writes image size pc dest

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter
