import BtcLean.Impl.ISA.X86.VerifyUnlockStrictRegularWitness
import BtcLean.Impl.ISA.X86.VerifyUnlockRegularRejection
import BtcLean.Impl.ISA.Spend.LegacyHashIsolated
import BtcLean.Impl.ISA.Spend.LegacyHashNone
import BtcLean.Impl.ISA.Core.SecpObjects

/-!
  # Public x86-64 rejections for three regular methods

  These spends select input two. The isolated SINGLE example has
  a strict signature with a zero first scalar. The other two have
  just the method byte before the key.

  Checked claims:
  * The isolated input retains a checked strict verification path.
  * Every example has a public rejection with the original caller
    registers for each writer scratch family.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (readLE)
open BtcLean.Impl.ISA.Core.SecpParse
open BtcLean.Script.Sighash (isSingle)
open Spend.LegacyHashExample

set_option maxRecDepth 65536

/-- Isolated SINGLE gives the measured failure status after checking
the strict pair on the selected input and two blank outputs. -/
theorem zeroIsolated_badX86 :
    let f := zeroIsolatedSource
    Script.scriptCheck .none zeroIsolatedCoins 2 zeroIsolated = false ∧
    ∃ a b p q, StrictFields f.signature.data.dropLast a b p q ∧
      PublicFieldsRegular pointBytes pairBytes zeroIsolated 2 f.input f.coin f.hash
        f.signature f.key 0x83 a b false ∧
      ∀ choices, ∃ out,
        RegularFieldsResult pointBytes pairBytes zeroIsolated 2 f.input f.coin f.hash
          f.signature.data f.key.data 0x83 a b choices false out ∧
        out.pc = 0x5000 ∧ out.fsBase = 0x6000 ∧ GetOp.Restored registers out.regs ∧
        out.regs 0 = 0 ∧ (readLE out.mem (registers 9) 4).truncate 32 = 2 := by
  intro f
  obtain ⟨⟨_, weight, member⟩, selected, ordered, spent, good, strict, _, last, _, regular⟩ :=
    zeroIsolated_fields
  obtain ⟨a, b, p, q, pair, run⟩ := reachEncodedRegular_of_weight faithful_example weight
    member ordered selected spent f.seq f.pk f.size f.same f.good good last regular strict
  rw [zeroIsolated_rejects] at run
  refine ⟨zeroIsolated_rejects, a, b, p, q, pair, run, ?_⟩
  intro choices
  obtain ⟨out, checked, pc, value, status⟩ := run.witness choices
  exact ⟨out, checked, pc, checked.restored.1, checked.restored.2, value, status⟩

/-- NONE omits the original output and rejects an empty DER body. -/
theorem noneEmptyRejected :
    let f := noOutputs
    let coins := [f.coin, f.coin, f.coin]
    Script.scriptCheck .none coins 2 f.tx = false ∧
    RejectsRegular pointBytes f.tx 2 f.input f.coin f.hash f.signature f.key 2 false ∧
    ∀ choices, ∃ out,
      RegularRejection pointBytes f.tx 2 f.input f.coin f.hash f.signature.data f.key.data
        2 choices out ∧
      out.pc = 0x5000 ∧ out.fsBase = 0x6000 ∧ GetOp.Restored registers out.regs ∧
      out.regs 0 = 0 ∧ (readLE out.mem (registers 9) 4).truncate 32 = 2 := by
  intro f coins
  obtain ⟨_, weight, member⟩ := noOutputs_fields.1
  have ordered : coins.length = f.tx.body.inputs.val.length := rfl
  have regular : ¬(isSingle (2 : UInt8).toUInt32 ∧ f.tx.body.outputs.val.length ≤ 2) :=
    fun h => (by decide : ¬isSingle (2 : UInt8).toUInt32) h.1
  have last : f.signature.data.getLast? = some 2 := rfl
  obtain ⟨failed, run⟩ := rejectRegular_of_weight pointBytes weight member ordered
    f.selected (by rfl) f.seq f.pk f.size f.same f.good last regular (.inr rfl)
  rw [failed] at run
  refine ⟨failed, run, ?_⟩
  intro choices
  obtain ⟨out, checked⟩ := run.witness choices
  exact ⟨out, checked, checked.result.1, checked.restored.1, checked.restored.2,
    checked.result.2⟩

/-- Present-output SINGLE retains the selected row after two
blanks and returns the empty DER failure. -/
theorem presentEmptyRejected :
    let f := presentSource
    let coins := [f.coin, f.coin, f.coin]
    Script.scriptCheck .none coins 2 present = false ∧
    RejectsRegular pointBytes present 2 f.input f.coin f.hash f.signature f.key 3 false ∧
    ∀ choices, ∃ out,
      RegularRejection pointBytes present 2 f.input f.coin f.hash f.signature.data f.key.data
        3 choices out ∧
      out.pc = 0x5000 ∧ out.fsBase = 0x6000 ∧ GetOp.Restored registers out.regs ∧
      out.regs 0 = 0 ∧ (readLE out.mem (registers 9) 4).truncate 32 = 2 := by
  intro f coins
  obtain ⟨⟨_, weight, member⟩, selected, _, rows, outputs, _⟩ := present_fields
  have ordered : coins.length = present.body.inputs.val.length := rows.symm
  have regular : ¬(isSingle (3 : UInt8).toUInt32 ∧ present.body.outputs.val.length ≤ 2) :=
    fun h => (by omega : ¬present.body.outputs.val.length ≤ 2) h.2
  have last : f.signature.data.getLast? = some 3 := rfl
  obtain ⟨failed, run⟩ := rejectRegular_of_weight pointBytes weight member ordered
    selected (by rfl) f.seq f.pk f.size f.same f.good last regular (.inr rfl)
  rw [failed] at run
  refine ⟨failed, run, ?_⟩
  intro choices
  obtain ⟨out, checked⟩ := run.witness choices
  exact ⟨out, checked, checked.result.1, checked.restored.1, checked.restored.2,
    checked.result.2⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
