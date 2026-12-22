import BtcLean.Impl.ISA.RV64.VerifyKeyHashRipemd
import BtcLean.Impl.ISA.RV64.VerifyVectorFinalized

/-!
  # Passing the digest between constructors

  Checked claims:
  * The RIPEMD-160 constructor sees the digest and all three stack entries.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open Verify (child)
open VerifyWitness (sp away)
open VerifySequencePool (permissions)
open VerifySequenceFixture (readable writable)
open Tokenizer (word)

set_option maxRecDepth 65536

variable {r : Nat → Word}
open VerifySequenceFixture (kept live)
open Core.SequencePool (reader)
variable {sig hash signature key : List UInt8} {ptr address array fresh : Word} {x y z : State}
variable {first : Memory}
variable [supplied : Core.CallerMemory (BitVec 64)] {start : State → Prop}

/-- The original guard source remains intact after the SHA constructor. -/
theorem VectorWriting.guard
    (entry : VectorWriting sig hash signature key ptr address array fresh x start) :
    readLE x.mem 0xd04a98 8 = 0x6028 ∧ readLE x.mem 0x6028 8 = 0xc0ffee := by
  obtain ⟨_, _, _, _, _, v, w, before, init, _, mem, _⟩ := entry.prior
  obtain ⟨_, _, _, cell, value, _⟩ := before
  obtain ⟨_, _, _, _, _, _, state, _⟩ := init
  rw [mem, state]
  exact ⟨(constructed_read _ (away (by decide)) (away (by decide))).trans cell,
    (constructed_read _ (away (by decide)) (away (by decide))).trans value⟩

/-- Machine state at the constructor following the two SHA method calls.
The input temporary contains the full digest and all three original
items remain on the stack. -/
def VectorRipemdEntry (sig hash signature key : List UInt8) (ptr address array fresh : Word)
    (first second : Memory) (x z t : State)
    (start : State → Prop) : Prop :=
  VectorFinalizing sig hash signature key ptr address array fresh first x z start ∧
  CheckedTrace permissions (afterFinalize second z) t ∧
  t.mem = (afterFinalize second z).mem ∧
  (∀ j, j ∉ [1, 8, 10] → t.regs j = (afterFinalize second z).regs j) ∧
  t.pc = coreRV64Ripemd160CtorBase ∧ t.regs 1 = coreRV64EvalScriptBase + 13052 ∧
  t.regs 2 = child sp ∧ t.regs 10 = ripemdReceiver ∧ t.regs 8 = ripemdReceiver ∧
  t.regs 20 = intermediate ∧ t.regs 25 = reader 20 ∧
  (∀ i (hi : i < (Sha256.sha256 key).length),
    t.mem (intermediate + word i) = (Sha256.sha256 key)[i].toBitVec) ∧
  Span permissions.readable ripemdReceiver 96 ∧ Span permissions.writable ripemdReceiver 96 ∧
  DisjointRead ripemdReceiver 96 intermediate 32 ∧
  readLE t.mem 0xd04a98 8 = 0x6028 ∧ readLE t.mem 0x6028 8 = 0xc0ffee ∧
  Text.Mapped coreRV64EvalScriptBase coreRV64EvalScript t.mem ∧ HashText t.mem ∧
  ∃ r, r 10 = sp + 56 ∧ Eval.Payload.Sequence.Incoming permissions live t.mem r
    [(ptr, signature), (address, key), (fresh, key)] array 4

/-- The checked caller reaches RIPEMD-160 with the full SHA-256
result and the original stack of three items. -/
theorem VectorFinalizing.ripemd
    (entry : VectorFinalizing sig hash signature key ptr address array fresh
    first x z start) (second : Memory) :
    ∃ t, VectorRipemdEntry sig hash signature key ptr address array fresh first second x z t
      start := by
  obtain ⟨y, hy⟩ : ∃ y, afterFinalize second z = y := ⟨_, rfl⟩
  obtain ⟨recent, total⟩ := entry.frames second
  have top : (afterFinalize second z).regs 2 = child sp := entry.top
  have temp : (afterFinalize second z).regs 20 = intermediate := entry.temp
  have dst : (afterFinalize second z).regs 25 = reader 20 := entry.dest
  have pc : (afterFinalize second z).pc = coreRV64EvalScriptBase + 13042 := entry.link
  have digest := entry.digest second
  rw [hy] at recent total top temp dst pc digest
  have image := framedText recent entry.image entry.writing.exec
  obtain ⟨t, run, target, link, ctx, base, same, mem⟩ := ripemdLink image entry.writing.exec top
  rw [← pc] at run
  change CheckedTrace permissions y t at run
  refine ⟨t, entry, ?_, ?_, ?_, target, link, (same 2 (by decide)).trans top,
    ctx, base, (same 20 (by decide)).trans temp, (same 25 (by decide)).trans dst,
    ?_, readable (by decide), writable (by decide) (by decide), away (by decide), ?_, ?_,
    run.mapped image entry.writing.exec.2, (entry.helpers.framed recent).after run, ?_⟩
  · rw [hy]; exact run
  · rw [hy]; exact mem
  · rw [hy]; exact same
  · rw [mem]; exact digest
  · rw [mem]; exact (total _ _ (away (by decide))).trans entry.writing.guard.1
  · rw [mem]; exact (total _ _ (away (by decide))).trans entry.writing.guard.2
  obtain ⟨r, header, stack⟩ := entry.writing.stack
  rw [mem]
  exact ⟨r, header, stack.afterFrame total (kept (by decide))
    (by rw [header]; exact away (by decide))⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
