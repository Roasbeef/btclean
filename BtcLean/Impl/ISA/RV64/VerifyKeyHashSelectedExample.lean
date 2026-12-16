import BtcLean.Impl.ISA.RV64.VerifyKeyHashSelectedReach
import BtcLean.Impl.ISA.Spend.LegacyHashExample

/-!
  # The selected third RV64 input at both copy boundaries

  Both calls use the same fixtures as x86-64. The first leaves an
  empty signature and selects an output that does not exist. The
  second moves all 520 bytes and retains 519 of them.

  Checked claims:
  * The one-byte signature gives the legacy constant digest.
  * The 520-byte signature reaches the call with the full 0x81 mode.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Example

open BtcLean.Impl.Btcd.RiscV
open Spend.LegacyHashExample (Fixture singleton bulk singleton_fields bulk_fields)
open Core.Legacy (caller)
open Core.Legacy.Readback (signingBytes signingHash checkSignature)
open Tokenizer (word)

set_option maxRecDepth 32768

/-- One concrete checker path reaches the selected hash entry with
both copies of the signature test in agreement. -/
def Reached (f : Fixture) (mode : UInt8) (out : State) : Prop :=
  let _ := caller f.tx 2 f.coin
  SelectedHash f.tx 2 f.coin f.hash f.signature.data mode out ∧
    ∃ ptr address array r q v,
      AtSignatureHash f.hash f.signature.data f.key.data ptr address array r q mode v out ∧
      localTest out = checkSignature out.mem (out.regs 8) (out.regs 11) array

/-- The selected input in either shared fixture supplies its final mode
byte and both vectors to the checked hash call. -/
theorem reached (f : Fixture) {mode : UInt8} (last : f.signature.data.getLast? = some mode) :
    ∃ out, Reached f mode out := by
  let supplied := caller f.tx 2 f.coin
  obtain ⟨ptr, address, array, _, _, _, _, _, out, _, _, _, call⟩ :=
    existsSignatureHash f.seq f.pk f.size f.same f.good last
  exact ⟨out, call.selected f.limits f.selected f.size, ptr, address, array, _, _, _, call,
    call.local_eq f.good last (f.seq.bounds f.signature (by simp)).2⟩

/-- On input two the one-byte 0x83 signature leaves an empty vector,
and reading the digest at the entered routine gives the legacy one. -/
theorem singleton_missing :
    ∃ out, Reached singleton 0x83 out ∧ singleton.signature.data.dropLast = [] ∧
      signingHash (signingBytes out.mem (out.regs 8) (out.regs 11)
        (UInt32.ofNat (out.regs 14).toNat)) = Script.Sighash.one := by
  obtain ⟨data, _, _, single, missing⟩ := singleton_fields
  obtain ⟨out, h⟩ := reached singleton (mode := 0x83) (by rw [data]; rfl)
  refine ⟨out, h, by rw [data]; rfl, h.1.digest.trans ?_⟩
  exact Script.Sighash.legacy_single_bug _ _ single missing

/-- The 520-byte path retains 519 bytes and passes 0x81, the third
input index and the original wide amount to the callee. -/
theorem bulk_ordinary :
    ∃ out, Reached bulk 0x81 out ∧ bulk.signature.data.dropLast.length = 519 ∧
      out.regs 14 = 0x81 ∧ out.regs 13 = word 2 ∧
      readLE out.mem (out.regs 15) 8 = 0x123456789abcd ∧ ¬Script.Sighash.isSingle 0x81 := by
  obtain ⟨size, last, _, value, ordinary⟩ := bulk_fields
  obtain ⟨out, h⟩ := reached bulk last
  refine ⟨out, h, by rw [List.length_dropLast, size], h.1.mode, h.1.index, ?_, ordinary⟩
  rw [h.1.amount, value]
  rfl

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.Example
