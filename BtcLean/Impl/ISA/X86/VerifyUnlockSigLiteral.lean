import BtcLean.Impl.ISA.X86.VerifyUnlockSigInputs

/-!
  # The x86-64 checker fields across the last three opcodes

  The CHECKSIG inputs are inside the interpreter frame, below the
  reader and separated from both counters and the spill at offset 112.

  Checked claims:
  * `AtEqualVerify.inputs` recovers the fields through literal publication.
  * `AtCheckSig.inputs` carries them from comparison to dispatch.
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

private theorem kept (old : CheckerInputs m)
    (keep : ∀ a n, Span live a n → DisjointRead (scratchAt (sp - 8)) 4104 a n →
      DisjointRead (sp + 1984#64) 24 a n → DisjointRead (sp + 112#64) 8 a n →
      DisjointRead (sp + 100#64) 4 a n → DisjointRead (sp + 108#64) 4 a n →
      DisjointRead (sp + 180#64) 4 a n → DisjointRead (sp + 184#64) 8 a n →
      DisjointRead (sp + 288#64) 24 a n → readLE heap a n = readLE m a n) :
    CheckerInputs heap := by
  simpa (disch := first | exact held (by decide) |
    exact separate (by decide) (by decide) (by decide)) only [CheckerInputs, keep] using old

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- Reading the literal, inserting its bytes and reading EQUALVERIFY
leave the checker, execution data, script start and flags unchanged. -/
theorem AtEqualVerify.inputs
    (site : AtEqualVerify hash signature key ptr address array fresh call result v)
    (old : CheckerInputs result.mem) (size : hash.length = 20) :
    CheckerInputs v.mem := by
  obtain ⟨checked, next, entry, pushed, advance, target⟩ := site.1
  obtain ⟨_, _, ended, loop, ready, placed, finish, atPush, endPush⟩ := pushed
  obtain ⟨_, slots, _⟩ := endPush.read.stack.storage.2.1.withReader
    endPush.read.stack.storage.2.2 (endPush.read.space size)
  have first := endPush.read.via.2.1.2.2.2.1
  obtain ⟨_, _, _, _, second, _⟩ := target.read.via
  apply kept (finish.inputs size old)
  intro a n span gap obj spill ops pos op cursor vec
  have lo : DisjointRead low 136 a n := gap.storeField 3968 136 (by decide)
  have through := endPush.push.kept slots (span.mono fun _ h => .inl (.inl h))
    (gap.storeField 4080 24 (by decide)) spill obj
  rw [target.mem, Eval.charge, ops.read_store,
    second _ _ (span.mono fun _ h => .inl (.inl h)) (lo.storeField 16 120 (by decide))
      cursor op vec, advance.path.mem, Eval.increment, pos.read_store, endPush.mem,
    through, first _ _ (span.mono fun _ h => .inl (.inl h)) lo cursor op vec,
    atPush.path.mem, Eval.increment, pos.read_store]

/-- Comparison and removal of both arguments, publication and removal
of true, and the CHECKSIG read and charge keep the checker inputs. -/
theorem AtCheckSig.inputs
    (site : AtCheckSig hash signature key array ptr address v u entry)
    (old : CheckerInputs v.mem) : CheckerInputs entry.mem := by
  obtain ⟨checked, next, read, pass, loop, arrived⟩ := site.via
  have ready : CheckerInputs checked.mem := old.after fun off n _ _ _ =>
    pass.reads.2 off n (by omega)
  exact kept ready fun a n span gap _ _ => (arrived.carry loop).2 a n span gap

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
