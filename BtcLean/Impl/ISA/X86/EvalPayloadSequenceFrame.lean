import BtcLean.Impl.ISA.X86.EvalPayloadSequenceSuccess

/-!
  # The saved x86-64 frame across arbitrary data pushes

  The number of opcodes and the next byte address advance independently.
  A nonempty push leaves the count of non-push operations at zero.

  Checked claims:
  * An update preserving the saved fields outside the reader outputs,
    position word and scratch slot retains the caller resources.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Payload

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)

open StackCopy (DataAllocation beforeMove bothArrays)
open StackItems (Items Owned withItems withRegion Contents)
open Numeric (pushLink pushLink_read)

set_option maxRecDepth 65536

variable {live : Word → Prop} {p : Permissions} {m heap out : Memory} {f : Flags}
  {r regs : Nat → Word}
  {base bias fn sp low fs canary stack old array ptr buf a err ret data stop current : Word}
  {op : UInt8} {tail rest bytes : List UInt8} {token : Script.Token}
  {n d cap k count : Nat} {items : Items} {tokens : List Script.Token}
  {s t u : State} {response : State → Option State}

variable {suffix : List UInt8} {start loop call : State} {finish cursor : Word}

namespace Sequence

/-- The interpreter keeps these facts across reader, copy and counter updates. -/
structure Frame (p : Permissions) (live : Word → Prop) (r : Nat → Word)
    (m : Memory) (low sp fs err ret stop : Word) (out : Memory) : Prop where
  /-- The original return information is intact. -/
  saved : Retained p out sp fs ret r
  /-- The stored references identify all reader outputs. -/
  refs : References out sp
  /-- There are no pending conditionals. -/
  depth : (readLE out (sp + 96#64) 4).truncate 32 = 0
  /-- A push does not increment the operation count. -/
  ops : (readLE out (sp + 100#64) 4).truncate 32 = 0
  /-- Minimal push policy is disabled. -/
  minimal : (readLE out (sp + 68#64) 4).truncate 32 = 0
  /-- The end of the original script remains fixed. -/
  last : readLE out (sp + 144#64) 8 = stop
  /-- The caller's status pointer is unchanged. -/
  slot : readLE out (sp + 152#64) 8 = err
  /-- The caller's main stack is in use. -/
  stack : readLE out (sp + 160#64) 8 = r 7
  /-- This is base evaluation. -/
  version : (readLE out (sp + 168#64) 4).truncate 32 = 0
  /-- The saved version test succeeded. -/
  one : readLE out (sp + 66#64) 1 = 1
  /-- The alternate stack is unallocated. -/
  alt : readLE out (sp + 320#64) 8 = 0
  /-- The alternate stack is empty. -/
  endAlt : readLE out (sp + 328#64) 8 = 0
  /-- Only the original pending writes are visible outside the frames and stack. -/
  prior : ∀ a n, Numeric.Outside live low (r 7) a n → DisjointRead sp 1848 a n →
    readLE out a n = readLE (pending err (r 9) m) a n
  /-- Live executable images survive all instructions and runtime calls. -/
  mapped : ∀ {a : Word} {code : Array (BitVec 8)}, Mapped a code m →
    UserSpan p.executable a code.size → Span live a code.size → Mapped a code out

/-- The fixed frame fields survive any operation changing just the mutable
slots, main stack and helper scratch space in the live set. -/
theorem Frame.after (frame : Frame p live r m low sp fs err ret stop heap)
    (same : ∀ (off : Word) (j : Nat), off.toNat + j ≤ 1856 →
      (off.toNat + j ≤ 108 ∨ 120 ≤ off.toNat) →
      (off.toNat + j ≤ 180 ∨ 192 ≤ off.toNat) →
      (off.toNat + j ≤ 288 ∨ 312 ≤ off.toNat) →
      readLE out (sp + off) j = readLE heap (sp + off) j)
    (key : readLE out (fs + 40) 8 = readLE heap (fs + 40) 8)
    (external : ∀ a n, Numeric.Outside live low (r 7) a n → DisjointRead sp 1848 a n →
      readLE out a n = readLE heap a n)
    (text : ∀ {a : Word} {code : Array (BitVec 8)}, Mapped a code heap →
      UserSpan p.executable a code.size → Span live a code.size → Mapped a code out) :
    Frame p live r m low sp fs err ret stop out := by
  refine ⟨frame.saved.after (fun _ h k => same _ _ (by omega) (by omega) (by omega)
      (by omega)) key (same _ _ (by decide) (by decide) (by decide) (by decide)),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun a n span gap => (external _ _ span gap).trans (frame.prior a n span gap),
    fun image ex span => text (frame.mapped image ex span) ex span⟩
  · simp (disch := decide) only [References, same]
    exact frame.refs
  · simp (disch := decide) only [same]
    exact frame.depth
  · simp (disch := decide) only [same]
    exact frame.ops
  · simp (disch := decide) only [same]
    exact frame.minimal
  · simp (disch := decide) only [same]
    exact frame.last
  · simp (disch := decide) only [same]
    exact frame.slot
  · simp (disch := decide) only [same]
    exact frame.stack
  · simp (disch := decide) only [same]
    exact frame.version
  · simp (disch := decide) only [same]
    exact frame.one
  · simp (disch := decide) only [same]
    exact frame.alt
  · simp (disch := decide) only [same]
    exact frame.endAlt

end Sequence

end BtcLean.Impl.ISA.X86.Eval.Payload
