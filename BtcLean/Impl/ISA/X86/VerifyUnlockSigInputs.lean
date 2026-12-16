import BtcLean.Impl.ISA.X86.VerifyUnlockSignature
import BtcLean.Impl.ISA.X86.VerifyUnlockCopy

/-!
  # The x86-64 checker inputs after the reached hash calls

  The interpreter saves the checker, execution data, script beginning
  and flags in four fields. The two counters straddle the flags word,
  so frame preservation must treat that four-byte interval separately.

  Checked claims:
  * `Writing.inputs` carries the actual four inputs through HASH160.
  * `HashComplete.inputs` preserves them across publication.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Core.StackItems (Items withRegion withItems prior)
open Core.SequencePool (reader payload headers)
open StackCopy (DataAllocation)
open BtcLean.Impl.ISA.TokenizerImages
open VerifyWitness (sp low)

set_option maxRecDepth 65536

variable {sig pk hash tail signature key : List UInt8} {tokens : List Script.Token}
  {m : Memory} {items : Items} {old stop ptr address : Word} {count : Nat} {v : State}

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Span)
variable {array fresh : Word} {last ctor back call done ripemd fin result ended : State}
  {scratch heap : Memory} {r : Nat → Word} {a : Word} {n : Nat}

variable {checked next start entry w u out req alloc : State} {yes : Bool}

open Eval.Payload.Sequence (occupied)
open BtcLean.Impl.Btcd.RiscV (storeLE)
variable {t point sent target before : State}

/-- The locking interpreter retains the checker and execution record,
the beginning of the locking program, and zero flags. -/
def CheckerInputs (m : Memory) : Prop :=
  readLE m (sp + 72#64) 8 = registers 8 ∧ readLE m (sp + 80#64) 8 = sp + 2304 ∧
  readLE m (sp + 88#64) 8 = data ∧ (readLE m (sp + 104#64) 4).truncate 32 = 0

/-- Reads on either side of the opcode count suffice to retain the inputs. -/
theorem CheckerInputs.after (h : CheckerInputs m)
    (same : ∀ off : Word, ∀ n : Nat, 72 ≤ off.toNat → off.toNat + n ≤ 108 →
      off.toNat + n ≤ 96 ∨ 104 ≤ off.toNat →
      readLE heap (sp + off) n = readLE m (sp + off) n) :
    CheckerInputs heap := by
  simpa (disch := decide) only [CheckerInputs, same] using h

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- Both the live OP_DUP prefix and the four reached hash calls
preserve the original locking interpreter's four arguments. -/
theorem Writing.inputs
    (h : Writing sig hash signature key array ptr address fresh last ctor back call)
    (sha : RipemdAt key call done ripemd)
    (ripe : RipemdFinished key scratch ripemd fin result) : CheckerInputs result.mem := by
  obtain ⟨old, v, t, u, req, dest, _, copy, _, entered, request, _, _, mem, _, ready, _⟩ :=
    h.prior.prior
  obtain ⟨s, lock, _, _, _, _, _, ⟨_, inputs⟩, _⟩ := copy
  obtain ⟨_, _, _, _, _, _, _, flags, checker, _, context, _⟩ := lock.call
  obtain ⟨a, b, c, d⟩ := inputs
  have initial : CheckerInputs t.mem := ⟨a.trans checker, b.trans context, c, d.trans flags⟩
  obtain ⟨_, _, _, state, _⟩ := entered
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, writes⟩ := state
  have reached : CheckerInputs u.mem := by
    refine initial.after fun off n lo hi gap => writes _ _ ⟨?_, ?_, ?_⟩ ?_ ?_
    · simpa [Eval.slots] using (Eval.belowReader sp).field off.toNat n (by omega)
    all_goals
      apply DisjointRead.atOffsets
      intro i
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
  have fx := (digestFrame request mem ready h.prior.path h.frame).extend
    (ripemd := ripemd) (result := result) sha.effects ripe.effects
  exact reached.after fun off n _ _ _ => fx.slot off n (by omega) (.inl (by omega))

omit supplied in
/-- Releasing the duplicate and publishing its digest keep all
four fields of the same interpreter invocation available. -/
theorem HashComplete.inputs
    (h : HashComplete hash signature key ptr address array fresh call result ended)
    (size : hash.length = 20) (before : CheckerInputs result.mem) :
    CheckerInputs ended.mem := by
  obtain ⟨copied, released, after, ⟨_, _, _, _, base, reserve, transfer, done⟩,
    del, step⟩ := h.via
  have keep := (done.kept reserve transfer).retained base.release.slots
  have last := del.retained (done.prepared base reserve transfer size).stack
  refine before.after fun off n _ _ _ => ?_
  rw [step.2.2.1, last.2 _ _ (by omega) (by omega) (.inl (by omega)),
    keep.2 _ _ (by omega) (by omega) (.inl (by omega)),
    base.release.retained.2 _ _ (by omega) (by omega) (.inl (by omega))]

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
