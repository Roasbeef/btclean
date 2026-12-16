import BtcLean.Impl.ISA.X86.VerifyUnlockCompareEntry

/-!
  # An x86-64 reply to the reached comparison

  A conforming C comparison constrains only the signed low 32 bits
  of RAX. The response leaves all other caller-saved registers free,
  clears DF and permits arbitrary changes to 4 KiB below the link.

  Checked claims:
  * Every admitted response returns to the linked test with intact
    array bounds, script object, thread base and frame.
  * The original caller memory is preserved outside scratch and link.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Core.SplitScript (src)
open Core.SequencePool (headers Earlier)
open Core.StackItems (withItems Items)
open VerifyWitness (sp low)

set_option maxRecDepth 65536

variable {sig pk hash tail signature key : List UInt8} {tokens : List Script.Token}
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

/-- Return with arbitrary caller-saved values apart from RAX.
The return register is selected separately by the C result relation. -/
def compareReturn (call : State) (ret : Word) (scratch : Memory)
    (volatile : Nat → Word) : State :=
  let back := hashReturn call ret call.mem scratch
  { back with regs := fun i =>
      if i ∈ [0, 3, 4, 5, 12, 13, 14, 15, dfSlot] then back.regs i else volatile i }

/-- At the test instruction RAX carries the service result. The
caller retains its original frame and occupied array bounds. -/
structure CompareBack (array ret : Word) (target back : State) : Prop where
  /-- The original call link selected the test. -/
  pc : back.pc = coreAMD64EvalScriptBase + 18118
  /-- The thread base remains unchanged. -/
  tls : back.fsBase = 0x6000
  /-- The direction flag is clear. -/
  direction : back.directionFlag = false
  /-- The caller's RSP, RBP and script register have been restored. -/
  regs : Eval.Live sp (registers 6) back.regs
  /-- The occupied end still follows the fourth slot. -/
  last : back.regs 3 = array + 96
  /-- The allocation starts at the same address. -/
  first : back.regs 14 = array
  /-- RAX contains the entire result, including its arbitrary high half. -/
  result : back.regs 0 = ret
  /-- Only the link and scratch may have changed in memory. -/
  frame : Framed target.mem back.mem (scratchAt (sp - 8)) 4104

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The modeled service restores the actual caller state independently
of its choice of scratch contents, result and volatile registers. -/
theorem AtCompare.returned
    (h : AtCompare hash signature key ptr address array fresh call result v invoked)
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

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
