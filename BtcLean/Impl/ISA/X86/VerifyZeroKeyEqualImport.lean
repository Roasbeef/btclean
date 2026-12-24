import BtcLean.Impl.ISA.X86.VerifyZeroKeyEqualEntry
import BtcLean.Impl.ISA.X86.VerifyUnlockEqualImport

/-!
  # The loaded comparison import

  The signature stays in the first slot. The empty key occupies the
  second slot and owns no bytes.

  Checked claims:
  * The caller's linked import still identifies the configured byte comparison.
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

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The charge store and the return link leave the stub mapped
and the loader slot unchanged. -/
theorem ZeroKeyEqualAt.comparison (h : ZeroKeyEqualAt hash array items next entry v)
    (size : hash.length = 20) {stub : State} (path : CheckedTrace permissions v stub)
    (link : stub.mem = Btcd.RiscV.storeLE 8 v.mem (sp - 8)
      (coreAMD64EvalScriptBase + 18118)) :
    Mapped coreAMD64MemcmpPLTBase coreAMD64MemcmpPLT stub.mem ∧
      readLE stub.mem coreAMD64MemcmpSlot 8 = comparePC := by
  have image := h.read.frame.source.comparison size
  refine ⟨Eval.preserve (h.route.trans path) image.1 (executable (by decide) (by decide)), ?_⟩
  have stack : DisjointRead (sp - 8) 8 coreAMD64MemcmpSlot 8 :=
    separate (by decide) (by decide) (by decide)
  have count : DisjointRead (sp + 100#64) 4 coreAMD64MemcmpSlot 8 :=
    separate (by decide) (by decide) (by decide)
  rw [link, stack.read_store, h.mem, Eval.charge, count.read_store, image.2]

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash.Backup
