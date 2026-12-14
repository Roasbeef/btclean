import BtcLean.Impl.ISA.RV64.VerifyPairExampleMemory

/-!
  # The two inline prevectors at the RV64 verifier

  The locked output uses a one-byte direct push of zero followed
  by a one-byte PUSHDATA1 of one. Both templates must inspect
  the same bytes as the interpreter.

  Checked claims:
  * The caller has a null witness and flags matching the selected input.
  * The interpreter and tokenizer can read the entire locking script.
-/

namespace BtcLean.Impl.ISA.RV64.VerifyPairExample

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open EngineWitness (interval separate Segment)
open Verify
open VerifyWitness (sp low fill away)

set_option maxRecDepth 16384

private theorem warmByte {a : Word} (i : Nat) (idx : parts[i]? = some (.image a #[1]))
    (ok : 0x8000 ≤ a.toNat ∧ a.toNat + 1 ≤ 0x81000000) :
    Eval.Initialized permissions memory (child sp) a := by
  have h : (child sp).toNat = 0x7660 := by decide
  exact ⟨⟨Nat.mod_one _, readable ok.2⟩, away (by omega), initialized i idx⟩

/-- The static guard checks and guard-acquisition helper are mapped
at the interpreter's bias. All four static guards are initialized. -/
theorem warm : Eval.Warm permissions memory coreRV64EvalScriptBase (child sp) :=
  ⟨Segment.mapped (i := 11) ordered rfl, executable (by decide +kernel),
    away (by decide +kernel), Segment.mapped (i := 17) ordered rfl,
    executable (by decide +kernel), away (by decide +kernel), warmByte 25 rfl (by decide),
    warmByte 26 rfl (by decide), warmByte 27 rfl (by decide), warmByte 28 rfl (by decide)⟩

/-- The caller supplies aligned access to the canary and the nonnull
status word, separate from both frames and all code and static guards. -/
theorem environment :
    Environment permissions memory coreRV64EvalScriptBase sp (regs 15) 0x6028 0xc0ffee := by
  refine ⟨warm, outside (by decide +kernel), outside (by decide +kernel), ?_,
    ⟨access (by decide), cell, outside (by decide)⟩,
    ⟨access (by decide), canary, outside (by decide)⟩,
    fun _ => ⟨⟨by decide, interval (by decide) ?_⟩, away (by decide), away (by decide)⟩⟩
  · intro off mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl <;> exact outside (by decide)
  · intro x lo hi
    exact .inl ⟨lo, hi⟩

/-- The unlocking prevector has a readable zero length in inline storage. -/
theorem unlocking : EmptyScript permissions memory sp (regs 15) (regs 10) :=
  ⟨⟨access (by decide), away (by decide), .inl (by decide +kernel)⟩, outside (by decide)⟩

private theorem clear {a : Word} {n : Nat}
    (ok : a.toNat + n ≤ 2 ^ 64 ∧ (a.toNat + n ≤ 0x7000 ∨ 0x8000 ≤ a.toNat)) :
    (Eval.slots (child sp)).Clear 112 a n := by
  have t : (child sp).toNat = 0x7660 := by decide
  unfold Eval.slots
  exact ⟨away (by dsimp; omega), away (by dsimp; omega), away (by dsimp; omega)⟩

/-- The reader, its writable frame and all five inline bytes
are available under the same permissions as the interpreter. -/
theorem reader : Eval.Reader permissions memory coreRV64EvalScriptBase (child sp)
    0x6028 (regs 11) PushExample.bytes.length :=
  ⟨Segment.mapped (i := 14) ordered rfl, executable (by decide +kernel),
    clear (by decide +kernel), clear (by decide), access (by decide), readable (by decide),
    writable (by decide) (by decide), ⟨access (by decide), cell, away (by decide)⟩,
    ⟨access (by decide), clear (by decide)⟩⟩

/-- The locking prevector points at the exact five script bytes used
by both btcd witnesses, from its inline base through 0x3005. -/
theorem locking : Locking permissions memory coreRV64EvalScriptBase sp (regs 15)
    0x6028 (regs 11) (regs 11) 0x3005 PushExample.bytes := by
  refine ⟨.inl ⟨by decide +kernel, by decide, rfl⟩, ⟨by decide, by decide, ?_⟩,
    access (by decide), access (by decide), outside (by decide), outside (by decide),
    reader, outside (by decide +kernel)⟩
  intro i hi
  have mapped := Segment.mapped (base := regs 11)
    (code := (PushExample.bytes.map UInt8.toBitVec).toArray) (i := 1) ordered rfl
  have seen := mapped i (by simpa using hi)
  simpa [memory, Tokenizer.word, getElem!_pos, hi] using seen

/-- Both template functions and sized delete remain available after
the interpreter. The caller's flag bits and omitted witness agree
with the selected transaction input. -/
theorem suffix : Suffix permissions live live memory 0 sp low 0x6028 regs
    PositiveExample.flags (PositiveExample.tx.inputWitness PositiveExample.index) :=
  ⟨fun _ h => h, kept (by decide +kernel), text 13 rfl (by decide +kernel),
    text 15 rfl (by decide +kernel), text 16 rfl (by decide +kernel),
    ⟨kept (by decide), away (by decide), outside (by decide)⟩,
    ⟨kept (by decide), away (by decide), outside (by decide)⟩,
    fun _ => PositiveExample.emptyWitness, (fun h => by cases h),
    ⟨kept (by decide), away (by decide)⟩, ⟨kept (by decide), fun _ => kept (by decide)⟩,
    kept (by decide), by decide, by decide, (fun h => by cases h), by decide⟩

end BtcLean.Impl.ISA.RV64.VerifyPairExample
