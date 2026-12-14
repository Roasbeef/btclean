import BtcLean.Impl.ISA.X86.EvalDupRelease
import BtcLean.Impl.ISA.X86.EvalDupEntry
import BtcLean.Impl.ISA.X86.EvalSplitReturn
import BtcLean.Impl.ISA.X86.EvalPayloadSequenceSpill

/-!
  # Storage behind the x86-64 OP_DUP handler

  The caller still owns the source payload. The old header array
  is protected separately because the later growth helper releases it.
  Only the operator new call may reuse two words just below its link.

  Checked claims:
  * The request and the transfer share an aligned live link.
  * The temporary header and the spill area miss the inherited data.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Dup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m heap out : Memory} {r regs : Nat → Word} {f : Flags}
  {base bias fn sp low fs err ret data stop canary old ptr buf array fresh : Word}
  {live : Word → Prop} {response : State → Option State} {s t u : State}
  {bytes : List UInt8} {n : Nat}

variable {stack script a : Word} {k : Nat} {start mid moved back : State}

open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.SpendImages
open StackCopy (DataAllocation beforeMove)
open Payload (above textAway linkAt)
open Payload.Sequence (spareKept keepSpan)

/-- The OP_DUP switch target at the common load bias. -/
abbrev site (bias : Word) := bias + coreAMD64EvalScriptBase + 6656

/-- The caller supplies executable images, the private interpreter
frame and a full stack with a single, nonempty inherited item. -/
structure Source (p : Permissions) (live : Word → Prop) (m : Memory)
    (bias sp low fs canary stack old buf : Word) (bytes : List UInt8) : Prop where
  /-- The interpreter shares the same bias as its helper. -/
  image : Mapped (bias + coreAMD64EvalScriptBase) coreAMD64EvalScript m
  /-- All handler blocks are executable. -/
  exec : UserSpan p.executable (bias + coreAMD64EvalScriptBase) coreAMD64EvalScript.size
  /-- External replies protect the interpreter. -/
  text : Span live (bias + coreAMD64EvalScriptBase) coreAMD64EvalScript.size
  /-- The growth helper's code, caller guard and scratch area are reserved. -/
  caller : Eval.Copy.Resources p live m (bias + coreAMD64EvalScriptBase + 1094)
    sp low stack fs canary
  /-- The release entry is mapped, executable and protected. -/
  release : Span live (bias + coreAMD64SizedDeleteBase) coreAMD64SizedDelete.size ∧
    Mapped (bias + coreAMD64SizedDeleteBase) coreAMD64SizedDelete m ∧
    UserSpan p.executable (bias + coreAMD64SizedDeleteBase) coreAMD64SizedDelete.size
  /-- The main header and the guard are outside the interpreter frame. -/
  frame : UserSpan p.readable sp 1848 ∧ UserSpan p.writable sp 1848 ∧
    Span live sp 1856 ∧ DisjointRead stack 24 sp 1856 ∧ DisjointRead sp 1848 (fs + 40) 8
  /-- The frame supports aligned temporary header stores. -/
  aligned : sp.toNat % 16 = 0
  /-- The argument still designates the supplied stack. -/
  arg : readLE m (sp + 160#64) 8 = stack
  /-- The main stack contains one slot, with no spare capacity. -/
  head : Output.Header m stack old (old + 24) (old + 24)
  /-- The old array is independent of the protected payload and caller. -/
  storage : DataAllocation live p old 24
  /-- The inherited vector owns the exact bytes to duplicate. -/
  item : Output.Holds m old buf (buf + word bytes.length) bytes
  /-- Only nonempty items within the Script limit are considered. -/
  size : 0 < bytes.length ∧ bytes.length ≤ 520
  /-- The source bytes remain separate from the temporary and all call frames. -/
  payload : UserSpan p.readable buf bytes.length ∧ Span live buf bytes.length ∧
    DisjointRead (low + 16) 120 buf bytes.length ∧ DisjointRead sp 1848 buf bytes.length

/-- Any subrange disjoint from the helper frame and link
also avoids the two allocation spill words. -/
theorem spillGap (depth : sp = low + 136) (free : DisjointRead (low + 16) 120 a n) :
    DisjointRead (sp - 24) 16 a n := by
  rw [Payload.Sequence.scratchAt depth]
  exact free.storeField 96 16 (by decide)

/-- The shared return slot is the last word in the helper space. -/
theorem linkGap (depth : sp = low + 136) (free : DisjointRead (low + 16) 120 a n) :
    DisjointRead (sp - 8) 8 a n := by
  rw [linkAt depth]
  exact free.storeField 112 8 (by decide)

/-- Runtime replies may reuse two words beneath the call link.
The inherited header remains live until the growth helper runs. -/
abbrev protectedAt (live : Word → Prop) (sp old : Word) :=
  beforeMove (spareKept live sp) old 1

/-- Every temporary call has the same readable, writable and live
link, including when operator new uses both spill slots. -/
theorem Source.link (env : Source p live m bias sp low fs canary stack old buf bytes) :
    UserSpan p.readable (sp - 8) 8 ∧ UserSpan p.writable (sp - 8) 8 ∧
    Span (protectedAt live sp old) (sp - 8) 8 ∧ (sp - 8).toNat % 16 = 8 := by
  have depth := env.caller.depth
  rw [linkAt depth]
  refine ⟨env.caller.read.field 112 8 (by decide), env.caller.write.field 112 8 (by decide),
    (keepSpan (env.caller.frame.field 112 8 (by decide)) ?_).mono (fun _ h => .inl h), ?_⟩
  · rw [Payload.Sequence.scratchAt depth]
    exact DisjointRead.atOffsets _ (by decide)
  · have align := env.caller.aligned
    rw [BitVec.toNat_add]
    change ((low + 16).toNat + 112) % 2 ^ 64 % 16 = 8
    omega

/-- Live regions outside the helper survive the allocation's private spills. -/
theorem Source.protect (env : Source p live m bias sp low fs canary stack old buf bytes)
    (region : Span live a n) (free : DisjointRead (low + 16) 120 a n) :
    Span (protectedAt live sp old) a n :=
  (keepSpan region (spillGap env.caller.depth free)).mono (fun _ h => .inl h)

/-- The temporary fits completely in the writable interpreter frame
and misses the original slot and payload. -/
theorem Source.temporary (env : Source p live m bias sp low fs canary stack old buf bytes) :
    Span live (sp + 736#64) 24 ∧ DisjointRead (sp + 736#64) 24 old 24 ∧
      DisjointRead (sp + 736#64) 24 buf bytes.length :=
  ⟨env.frame.2.2.1.field 736 24 (by decide),
    (env.storage.apart env.frame.2.2.1).flip.storeField 736 24 (by decide),
    env.payload.2.2.2.storeField 736 24 (by decide)⟩

end BtcLean.Impl.ISA.X86.Eval.Dup
