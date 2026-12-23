import BtcLean.Impl.ISA.RV64.VerifyZeroKeyAdvance
import BtcLean.Impl.ISA.RV64.VerifyVectorPlacedStore

/-!
  # Reading the locking suffix after the null-key digest

  Checked claims:
  * All protected fields agree with the original caller.
  * The literal reader and the verifier frame remain available.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

set_option maxRecDepth 65536

section

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages

open VerifySequenceFixture (kept)
variable {signature key : List UInt8} {ptr address array fresh : Word} {t : State}
open BtcLean.Impl.ISA.TokenizerImages
variable {a out : State}
open BtcLean.Impl.ISA.SpendImages

/-- Popping the null key and installing the digest preserve
the interpreter and verifier frames, including the stack guard. -/
theorem EmptyStacked.caller (run : EmptyStacked ptr address array fresh signature key out t) :
    PreservesCaller out.mem t.mem := by
  intro a fit low gap
  exact run.read (kept fit) (callerAway fit low gap (by decide))
    (callerAway fit low gap (by decide))

end

section

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifyWitness (sp away)
open VerifySequencePool (permissions)

open VerifySequenceFixture (live)
variable {sig hash signature key : List UInt8} {ptr address array fresh : Word} {x t : State}
open BtcLean.Impl.ISA.TokenizerImages
variable {a b out : State}
open BtcLean.Impl.ISA.SpendImages
open VerifySequenceFixture (regs outside)
open VerifyWitness (low)
variable [supplied : Core.CallerMemory (BitVec 64)]

/-- A read from the script, checker or guard cell agrees with
the original image after all previous instructions and services. -/
theorem EmptyStacked.readFrom {p : Word} {n : Nat}
    (run : EmptyStacked ptr address array fresh signature key out t)
    (origin : EmptyHistory sig hash signature key ptr address array fresh out)
    (region : 0x3000 ≤ p.toNat ∧ p.toNat + n ≤ 0x4000000 ∧
      (p.toNat + n ≤ 0x4000 ∨ (0x4800 ≤ p.toNat ∧ p.toNat + n ≤ 0x4900) ∨
        0x8000 ≤ p.toNat)) :
    readLE t.mem p n =
      readLE (VerifySequenceFixture.memory (118 :: 169 :: 20 :: (hash ++ [136, 172]))) p n := by
  have held := VerifySequenceFixture.keptRegion region.2.1
  have ro : Span (fun x => ¬permissions.writable x) p n := by
    apply EngineWitness.interval (by omega)
    intro x lo hi
    simp only [permissions]
    omega
  have apart {q : Word} {k : Nat} (loc : q.toNat + k ≤ 2 ^ 64 ∧
      (0x4000 ≤ q.toNat ∧ q.toNat + k ≤ 0x4800 ∨
        0x4900 ≤ q.toNat ∧ q.toNat + k ≤ 0x8000 ∨ 0x4000000 ≤ q.toNat)) :
      DisjointRead q k p n := away (by omega)
  have safe : Verify.Protected live sp low (regs 15) p n :=
    ⟨held, apart (by decide), outside (by omega)⟩
  obtain ⟨_, _, _, frame, _, _, _, _, _, _, _, _, _, sub, keep, first, step, after⟩ := origin
  have trace {a b : State} (path : CheckedTrace permissions a b) :
      readLE b.mem p n = readLE a.mem p n := by
    have same : Tokenizer.Keeps (fun x => ¬permissions.writable x) a.mem b.mem :=
      fun _ h => path.frame h
    exact same.read ro
  rw [run.read held (apart (by decide)) (apart (by decide)),
    frame _ _ (apart (by decide)) (apart (by decide)),
    trace after, emptyDuplicateRead step (held.mono sub) ro,
    trace first, keep _ _ safe]
  exact Core.SplitScript.frame _ sig _ _ (Core.SplitScript.apart (by omega))

end

section

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open Verify (child)
open VerifyWitness (sp away)
open VerifySequencePool (permissions)
open VerifySequenceFixture (imageIndex readable writable access)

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
theorem EmptyStacked.scriptEndFrom
    (run : EmptyStacked ptr address array fresh signature key out t)
    (origin : EmptyHistory sig hash signature key ptr address array fresh out)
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
theorem EmptyStacked.inputsFrom {reserved : Word → Prop}
    (run : EmptyStacked ptr address array fresh signature key out t)
    (origin : EmptyHistory sig hash signature key ptr address array fresh out)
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

end

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
