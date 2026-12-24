import BtcLean.Impl.ISA.X86.VerifyZeroKeyCompareSite
import BtcLean.Impl.ISA.X86.VerifyUnlockCompareReply

/-!
  # A comparison reply above the empty key

  The signature stays in the first slot. The empty key occupies the
  second slot and owns no bytes.

  Checked claims:
  * The comparison returns to the linked test for every permitted scratch and volatile file.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Core.SplitScript (src)
open Core.SequencePool (headers Earlier)
open Core.StackItems (withItems Items)
open VerifyWitness (sp low)

set_option maxRecDepth 65536

variable {sig pk hash tail signature : List UInt8} {tokens : List Script.Token}
  {m : Memory} {items : Items} {old stop ptr address : Word} {count : Nat} {v : State}

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.TokenizerImages
open Core.SequencePool (reader payload)
open Core.StackItems (withRegion)
open Eval.Payload.Sequence (occupied)

variable {array fresh : Word} {last ctor back call done ripemd fin result ended : State}
  {scratch heap : Memory} {r : Nat → Word} {a : Word} {n : Nat}

open Eval.Payload (SpareInputs SpareStack SpareCalls SpareReady withBuffer spareLive)
open Eval.Payload.Sequence (inserting spareKept)
open StackCopy (DataAllocation)

variable {loop ready copied placed : State} {dst : Word}

open Eval.Payload (SecondCall SecondPath ReadKeeps)

variable {checked next start entry : State}

open Core.StackItems (prior)

variable {invoked : State} {ret : Word}

open Scan (Framed)

variable {volatile : Nat → Word} {out : State}

/-- The modeled service restores the actual caller state independently
of its choice of scratch contents, result and volatile registers. -/
theorem AtZeroKeyCompare.returned [supplied : Core.CallerMemory (BitVec 64)]
    (h : AtZeroKeyCompare hash signature array fresh call result v invoked)
    (ret : Word) (scratch : Memory) (volatile : Nat → Word) :
    CompareBack array ret v (compareReturn invoked ret scratch volatile) := by
  obtain ⟨pc, top, tls, df, last, fp, script, _, first, value, kept⟩ :=
    h.library.resumed (value := ret) invoked.mem scratch
  refine ⟨pc, tls.trans h.request.tls, df, ⟨top, fp.trans h.request.rbp,
    script.trans h.request.script⟩, last.trans h.request.last, first.trans h.request.first,
    value, ?_⟩
  intro a n gap
  have hi : DisjointRead (sp - 8) 8 a n := gap.storeField 4096 8 (by decide)
  have lo : DisjointRead (scratchAt (sp - 8)) 4096 a n := gap.storeField 0 4096 (by decide)
  refine (kept a n lo).trans ?_
  rw [h.request.mem, hi.read_store]

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
