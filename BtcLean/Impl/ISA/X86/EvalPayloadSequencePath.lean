import BtcLean.Impl.ISA.X86.EvalPayloadSequenceLoop
import BtcLean.Impl.ISA.X86.EvalPayloadSequenceSpill
import BtcLean.Impl.ISA.X86.EvalPayloadSequenceSuffix

/-!
  # Call history of a nonempty x86-64 push sequence

  Each checkpoint follows the actual stack-size check. An iteration
  carries the checked reader call and return, the full or spare stack
  insertion, and the checked path back to that checkpoint. A single
  responder handles every external request.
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

/-- Stack, reader and script coordinates after a completed insertion. -/
structure Mark where
  /-- Execution has reached the position increment at +723. -/
  state : State
  /-- The stack retains this complete allocation. -/
  array : Word
  /-- The stack capacity is measured in 24-byte entries. -/
  count : Nat
  /-- The payloads are listed in push order. -/
  items : Items
  /-- The reader owns a separate buffer. -/
  buf : Word
  /-- The reader capacity is measured in bytes. -/
  cap : Nat
  /-- The latest payload may be shorter than the allocation. -/
  bytes : List UInt8
  /-- The cursor points just after this push. -/
  cursor : Word
  /-- These are the unconsumed bytes. -/
  rest : List UInt8

/-- The state at the common depth-success checkpoint. -/
def Current (p : Permissions) (live : Word → Prop) (r : Nat → Word) (m : Memory)
    (base low sp fs err ret stop : Word) (h : Mark) : Prop :=
  Point p live r m low sp fs err ret stop h.array h.count h.items h.buf h.cap
    (base + 723) h.cursor (h.items.length - 1) h.bytes h.state ∧ h.bytes.length ≤ h.cap

/-- The first reader and first copy obtain independent storage from the
null input vectors, then checked execution reaches the position update. -/
def Initial (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (base fn sp low data : Word) (program : List UInt8) (start : State) (h : Mark) : Prop :=
  ∃ op tail token rest buf array ptr entry copied state,
    program = op :: tail ∧ Script.Token.read op tail = some (token, rest) ∧
    Allocated p live response base sp low buf token.data.length start entry ∧
    Insertion p live response base fn low buf array ptr token.data.length entry copied ∧
    CheckedTrace p copied state ∧ state.pc = base + 723 ∧
    h = ⟨state, array, 1, [(ptr, token.data)], buf, token.data.length, token.data,
      data + word token.byteSize, rest⟩

/-- Reentry sets up the actual CALL to the reader with the previous
payload length and capacity and the current remaining suffix. -/
def Invoke (p : Permissions) (base sp fs stop : Word) (h : Mark) (call : State) : Prop :=
  ∃ loop, CheckedTrace p h.state loop ∧ loop.pc = base + 490 ∧ CheckedTrace p loop call ∧
    SecondCall base sp fs h.cursor stop h.buf h.cap h.rest loop call (h.buf + word h.bytes.length)

/-- Reading the next token may replace and delete the old reader buffer. -/
def Loaded (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (base sp low fs stop : Word) (h : Mark) (dest : Word) (n : Nat) (t : State) : Prop :=
  ∃ call, Invoke p base sp fs stop h call ∧
    SecondPath p (occupied live h.array h.count h.items) response base sp low h.buf h.cap dest
      n call t ∧ t.pc = base + 533

/-- The full tuple of calls up to the size test, distinguishing growth
and release from allocation of the payload alone. -/
def Placed (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (bias fn sp low fs stack old array buf ptr : Word) (d count next n : Nat) (s t : State) :
    Prop :=
  if d = count then next = 2 * d ∧
    FullVia p live response bias fn sp low fs stack old array buf ptr d n s t
  else array = old ∧ next = count ∧
    SpareCalls p (spareLive (spareKept live sp) old count) response bias fn sp buf ptr n s t

/-- The two paths to the depth test differ in whether they grow the array. -/
def Added (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (bias fn sp low fs stack old array buf ptr : Word) (d count next n : Nat) (s t : State) :
    Prop :=
  ∃ u, Placed p live response bias fn sp low fs stack old array buf ptr d count next n s u ∧
    CheckedTrace p u t ∧ t.pc = bias + coreAMD64EvalScriptBase + 723

/-- One checked iteration consumes exactly one token and appends one payload. -/
def Iteration (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (bias fn sp low fs stack stop : Word) (h next : Mark) : Prop :=
  ∃ op tail token rest buf loaded array count ptr t,
    h.rest = op :: tail ∧ Script.Token.read op tail = some (token, rest) ∧
    Loaded p live response (bias + coreAMD64EvalScriptBase) sp low fs stop h buf
      token.data.length loaded ∧
    Added p (inserting live buf (max h.cap token.data.length) h.items) response
      bias fn sp low fs stack h.array array buf ptr h.items.length h.count count token.data.length
      loaded t ∧
    next = ⟨t, array, count, h.items ++ [(ptr, token.data)], buf,
      max h.cap token.data.length, token.data, h.cursor + word token.byteSize, rest⟩

/-- The history grows by exactly one reader and one insertion per iteration. -/
def History (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (bias fn sp low fs data stop : Word) (program : List UInt8) (start : State) (h : Mark) : Prop :=
  ∃ first, Initial p live response (bias + coreAMD64EvalScriptBase) fn sp low data program
      start first ∧
    Relation.ReflTransGen (Iteration p live response bias fn sp low fs (start.regs 7) stop)
      first h

/-- The complete call history consumes the script and releases the final
reader allocation, leaving the caller's array and payloads live. -/
def Reached (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (bias fn sp low fs data stop : Word) (program : List UInt8)
    (start : State) (array : Word) (count : Nat)
    (items : Items) (back : State) : Prop :=
  ∃ h,
    History p live response bias fn sp low fs data stop program start h ∧
    h.rest = [] ∧ h.array = array ∧ h.count = count ∧ h.items = items ∧
    ViaDelete p (protect live low array count items) response (bias + coreAMD64EvalScriptBase)
      sp h.buf h.cap h.state back

end Sequence

end BtcLean.Impl.ISA.X86.Eval.Payload
