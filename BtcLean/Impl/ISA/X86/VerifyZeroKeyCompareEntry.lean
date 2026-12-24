import BtcLean.Impl.ISA.X86.VerifyZeroKeyCompare
import BtcLean.Impl.ISA.X86.VerifyUnlockCompareEntry

/-!
  # The comparison library entry

  The signature stays in the first slot. The empty key occupies the
  second slot and owns no bytes.

  Checked claims:
  * The actual handler enters the loaded import with the required direction and return link.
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

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The completed commitment push finishes with DF clear, derived
from the actual transfer reply and subsequent checked instructions. -/
theorem ZeroKeyCommitment.direction
    (h : ZeroKeyCommitment hash signature array fresh call result checked) :
    checked.directionFlag = false := by
  obtain ⟨_, _, _, _, _, _, _, _, final⟩ := h
  obtain ⟨_, _, via⟩ := final.push.calls
  rw [Eval.Payload.SpareViaCopy, ite_eq_right (by decide)] at via
  obtain ⟨back, ⟨transfer, _, req, _, _, _, _, reply, _⟩, path⟩ := via
  have eq : respond transfer = some (copy transfer) := by
    simp only [respond, req.1]
    rfl
  rw [eq, Option.some.injEq] at reply
  subst back
  rw [final.test.direction, path.direction]
  exact (VerifyWitness.resume_direction transfer (transfer.regs 7)).1

/-- The reached import satisfies the entry ABI with the real
+18118 return link, including the saved direction flag condition. -/
theorem AtZeroKeyCompare.library
    (h : AtZeroKeyCompare hash signature array fresh call result v invoked) :
    LibraryEntry invoked (coreAMD64EvalScriptBase + 18118) := by
  obtain ⟨checked, next, entry, pushed, loop, handler⟩ := h.prior.1
  obtain ⟨_, out, read, _, step, eq⟩ := handler.read.via.1
  subst out
  apply libraryEntry h.request.rsp _ _ (by decide)
  · have df : invoked.directionFlag = v.directionFlag :=
      congrArg (fun word : Word => word.getLsbD 0) h.request.df
    rw [df, handler.route.direction, CheckedTrace.direction (read.tail step),
      loop.path.path.direction, pushed.direction]
  rw [h.request.mem]
  exact Btcd.RiscV.readLE_store64 _ _ _

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
