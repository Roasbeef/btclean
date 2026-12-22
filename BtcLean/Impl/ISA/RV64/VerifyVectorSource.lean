import BtcLean.Impl.ISA.RV64.VerifyKeyHashSource
import BtcLean.Impl.ISA.RV64.VerifyVectorConstant

/-!
  # The reader environment after HASH160

  Checked claims:
  * The linked reader sees the end of the script, the guard and both allocator images.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open Verify (child)
open VerifyWitness (sp away)
open VerifySequencePool (permissions)
open VerifySequenceFixture (imageIndex readable writable access)

set_option maxRecDepth 65536

open VerifySequenceFixture (kept live)
variable {sig hash signature key : List UInt8} {ptr address array fresh : Word} {t : State}
open BtcLean.Impl.ISA.TokenizerImages
variable {a out : State}
open Core.SequencePool (payload)
open BtcLean.Impl.ISA.SpendImages
open Eval.Payload.Sequence (protectSpan)
open Eval.Payload.Sequence (protect)
variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The prevector still gives the end of the 25-byte script and
the guard indirection still points to the caller's canary. -/
theorem VectorStacked.scriptEndFrom
    (run : VectorStacked ptr address array fresh signature key out t)
    (origin : VectorHandlerHistory sig hash signature key ptr address array fresh out)
    (size : hash.length = 20) :
    Core.EndAt t.mem 0x3000 (0x10000 + 25) ∧
      readLE t.mem (coreRV64EvalScriptBase + 0x6bba48) 8 = 0x6028 := by
  let pk := 118 :: 169 :: 20 :: (hash ++ [136, 172])
  have length : pk.length = 25 := by simp [pk, size]
  have small : pk.length ≤ 10000 := by omega
  have lay := VerifySequenceFixture.ordered small
  refine ⟨⟨0x10000, pk.length, .inr ⟨?_, ?_⟩, by omega, by rw [length]; rfl⟩, ?_⟩
  · rw [run.readFrom origin (by decide)]
    exact Core.SequenceScript.readSizeWith (i := 3) lay rfl (by omega)
  · rw [run.readFrom origin (by decide)]
    exact EngineWitness.Segment.readFieldWith (i := 1) lay rfl
  rw [run.readFrom origin (by decide)]
  exact VerifySequenceFixture.cell small

/-- The next reader and its two library entries are available
with the existing three items protected throughout the call. -/
theorem VectorStacked.inputsFrom {reserved : Word → Prop}
    (run : VectorStacked ptr address array fresh signature key out t)
    (origin : VectorHandlerHistory sig hash signature key ptr address array fresh out)
    (sub : ∀ a, live a → reserved a) (size : hash.length = 20) :
    let items := [(ptr, signature), (address, key), (payload 2, Hash160.hash160 key)]
    Eval.Reader permissions t.mem coreRV64EvalScriptBase (child sp) 0x6028 (0x10000 + 2) 23 ∧
    Eval.Payload.Inputs permissions (protect reserved items array 4) t.mem coreRV64EvalScriptBase
      (child sp) 0x6028 (0x10000 + 2) 23 := by
  obtain ⟨rd, rx⟩ := origin.code size .reader (imageIndex coreRV64GetOpBase) rfl (by decide +kernel)
  obtain ⟨alloc, ax⟩ :=
    origin.code size .allocate (imageIndex coreRV64OperatorNewBase) rfl (by decide +kernel)
  obtain ⟨del, dx⟩ :=
    origin.code size .delete (imageIndex coreRV64SizedDeleteBase) rfl (by decide +kernel)
  have cell := (run.scriptEndFrom origin size).2
  have loaded := run.mapped (kept (by decide +kernel)) (away (by decide +kernel))
    (away (by decide +kernel)) rd
  have newCode := run.mapped (kept (by decide +kernel)) (away (by decide +kernel))
    (away (by decide +kernel)) alloc
  have release := run.mapped (kept (by decide +kernel)) (away (by decide +kernel))
    (away (by decide +kernel)) del
  exact ⟨⟨loaded, rx, Eval.clearSlots (away (by decide +kernel)) (away (by decide +kernel)),
    Eval.clearSlots (away (by decide)) (away (by decide)), access (by decide),
    readable (by decide), writable (by decide) (by decide),
    ⟨access (by decide), cell, away (by decide)⟩,
    ⟨access (by decide), Eval.clearSlots (away (by decide)) (away (by decide))⟩⟩,
    ⟨protectSpan ((kept (by decide)).mono sub),
      protectSpan ((kept (by decide)).mono sub), by decide,
      protectSpan ((kept (by decide)).mono sub), protectSpan ((kept (by decide)).mono sub),
      protectSpan ((kept (by decide +kernel)).mono sub),
      ⟨protectSpan ((kept (by decide)).mono sub), newCode, ax⟩,
      ⟨protectSpan ((kept (by decide)).mono sub), release, dx⟩⟩⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
