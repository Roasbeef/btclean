import BtcLean.Impl.ISA.Spend.LegacyHashExample
import BtcLean.Impl.ISA.X86.VerifyUnlockLegacyReach

/-!
  # Two selected x86-64 transactions at SignatureHash entry

  Each witness starts with a three-input transaction installed before
  VerifyScript. Its selected input has no output at the same index.
  The examples exercise the single-byte and bulk copies. The expected
  signing bytes are read from the reached memory.

  Checked claims:
  * A singleton signature leaves the empty vector and selects the
    missing-output value one.
  * A maximum-length signature leaves 519 bytes and selects the
    ordinary preimage despite the missing output.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.LegacyExample

open BtcLean.Impl.Btcd.RiscV (readLE)
open BtcLean.Impl.ISA.EvalImages
open Core.Legacy (checker)
open Core.Legacy.Readback (item signingBytes signingHash)
open Spend.LegacyHashExample (Fixture singleton bulk singleton_fields bulk_fields)

set_option maxRecDepth 65536

/-- A checked path from the installed example reaches the hash call
with the specified method byte. -/
def AtHash (f : Fixture) (method : UInt8) (t : State) : Prop :=
  ∃ ptr address array v u, LegacyHashEntry f.tx 2 f.coin f.hash f.signature.data f.key.data
    ptr address array method v u t

/-- Every example reaches the pinned entry with its own final byte. -/
theorem reaches (f : Fixture) {method : UInt8}
    (last : f.signature.data.getLast? = some method) : ∃ t, AtHash f method t := by
  let _ := Core.Legacy.caller f.tx 2 f.coin
  obtain ⟨array, ptr, address, _, v, u, got, t, route⟩ :=
    (reachLegacyHash f.limits f.selected f.seq f.pk f.size f.same f.good).witness
  have eq := Option.some.inj (route.reached.last.symm.trans last)
  subst got
  exact ⟨t, ptr, address, array, v, u, route⟩

/-- The selected singleton reaches the call with a wide amount, empty
signature and the full missing-output SINGLE method byte. -/
theorem singleton_hash :
    ∃ t, AtHash singleton 0x83 t ∧ t.pc = coreAMD64SignatureHashBase ∧
      readLE t.mem (t.regs 9) 8 = 0x123456789abcd ∧ t.regs 8 = 0x83 ∧
      item t.mem (t.regs 13) = [] ∧
      signingBytes t.mem checker (t.regs 6) 0x83 = none ∧
      signingHash (signingBytes t.mem checker (t.regs 6) 0x83) = Script.Sighash.one := by
  obtain ⟨t, path⟩ := reaches singleton (method := 0x83) (by rw [singleton_fields.1]; rfl)
  refine ⟨t, path, ?_⟩
  obtain ⟨_, _, _, _, _, h⟩ := path
  exact ⟨h.pc, h.selected.2.2.1, h.args.2, h.signatureBytes,
    Core.Legacy.Readback.singleMissing (tx := singleton.tx) h.fields.1 h.fields.2
      singleton.limits (by decide) singleton_fields.2.2.2.1 singleton_fields.2.2.2.2
      (t.regs 6)⟩

/-- The largest signature reaches the call with all 519 remaining
bytes and the ordinary preimage for the full method byte. -/
theorem bulk_hash :
    ∃ t, AtHash bulk 0x81 t ∧ t.pc = coreAMD64SignatureHashBase ∧
      readLE t.mem (t.regs 9) 8 = 0x123456789abcd ∧ t.regs 8 = 0x81 ∧
      (item t.mem (t.regs 13)).length = 519 ∧
      signingBytes t.mem checker (t.regs 6) 0x81 =
        some (Script.Sighash.legacyPreimage (Spend.keyHashCode bulk.hash bulk.signature.data)
          bulk.tx.body 2 0x81) := by
  let _ := Core.Legacy.caller bulk.tx 2 bulk.coin
  obtain ⟨t, path⟩ := reaches bulk bulk_fields.2.1
  refine ⟨t, path, ?_⟩
  obtain ⟨_, _, _, _, _, h⟩ := path
  refine ⟨h.pc, h.selected.2.2.1, h.args.2, ?_, ?_⟩
  · rw [h.signatureBytes, List.length_dropLast, bulk_fields.1]
  obtain ⟨_, _, _, _, _, _, _, _, _, _, call⟩ := h.reached.path
  obtain ⟨storage, data⟩ := call.memory.legacyScript bulk.size
  rw [h.args.1]
  exact Core.Legacy.Readback.encoded (tx := bulk.tx) (method := 0x81)
    (code := Spend.LegacyInputs.keyHashScript bulk.hash bulk.signature.data bulk.size)
    h.fields.1 h.fields.2 bulk.limits (by decide) (fun bad => bulk_fields.2.2.2.2 bad.1)
    storage data (Spend.LegacyInputs.keyHash_encoded bulk.size)

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.LegacyExample
