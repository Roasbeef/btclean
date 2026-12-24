import BtcLean.Impl.ISA.X86.VerifyZeroKeySigDispatch
import BtcLean.Impl.ISA.X86.VerifyUnlockCheckSig

/-!
  # Preserving caller state during the charged dispatch

  The signature stays in the first slot. The empty key occupies the
  second slot and owns no bytes.

  Checked claims:
  * The checked final read and dispatch keep the caller's selected reads.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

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

variable {sig pk hash tail signature : List UInt8} {tokens : List Script.Token}
  {m : Memory} {items : Items} {old stop ptr address : Word} {count : Nat} {v : State}

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Span)
variable {array fresh : Word} {last ctor back call done ripemd fin result ended : State}
  {scratch heap : Memory} {r : Nat → Word} {a : Word} {n : Nat}

variable {checked next start entry w u out req alloc : State} {yes : Bool}

open Eval.Payload.Sequence (occupied)
open BtcLean.Impl.Btcd.RiscV (storeLE)
variable {t point sent target before : State}

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The linked final read and dispatch preserve the precise call
frame outside the reader, opcode, cursor and two counter writes. -/
theorem ZeroKeySigAt.carry (h : ZeroKeySigAt hash array items next entry target)
    (loop : ZeroKeySigLoop hash array items checked next) :
    CheckedTrace permissions checked target ∧ SigReads checked.mem target.mem := by
  obtain ⟨⟨_, out, run, _, step, eq⟩, _, _, _, keep, _⟩ := h.read.via
  subst out
  have start : SigReads checked.mem next.mem := by rw [loop.mem]; exact .increment _
  have charged : SigReads entry.mem target.mem := by rw [h.mem]; exact .charged _
  exact ⟨loop.trace.trans ((run.tail step).trans h.trace),
    (start.trans (.reader keep)).trans charged⟩

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
