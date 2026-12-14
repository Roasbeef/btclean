import BtcLean.Impl.ISA.X86.EvalPayloadSequencePath

/-!
  # The x86-64 push sequence runtime boundary

  The first read starts from a null vector. Each later obligation
  concerns a reached checkpoint and the precise reader or stack storage
  live on that branch. These contracts make no assumption about the
  verdict, stack contents after a push, or success of execution.

  The spare-path allocator preserves the helper frame in the live set.
  The separate finite replay runs operator new and spills two words at
  [sp - 24, sp - 8), below the link at sp - 8. That replay exercises the
  linked instructions with different scratch effects from this contract.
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

/-- The live set retains the reader, all earlier payloads and any
array that the selected insertion must keep. -/
def AddRuntime (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (bias fn sp low fs stack old buf : Word) (d count n : Nat) (s : State) : Prop :=
  if d = count then FullRuntime p live response bias fn sp low fs stack old buf d n s
  else SpareRuntime p live response bias fn sp old count n s.mem s

/-- A successful reader call publishes the opcode and exact next
cursor while advancing neither the opcode position nor the stack. -/
def Decoded (p : Permissions) (live : Word → Prop) (r : Nat → Word) (m : Memory)
    (base sp low fs err ret stop : Word) (h : Mark) (buf : Word) (token : Script.Token)
    (s : State) : Prop :=
  Point p live r m low sp fs err ret stop h.array h.count h.items buf
    (max h.cap token.data.length) (base + 533) (h.cursor + word token.byteSize) h.items.length
    token.data s ∧ s.regs 0 = 1 ∧ readLE s.mem (sp + 180#64) 4 = word token.opcode.toNat

/-- One responder supplies allocation, release and bulk-copy contracts
only at reached stages, protecting the complete stack while reading. -/
structure Runtime (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (bias fn sp low fs err canary ret data stop : Word) (r : Nat → Word) (f : Flags) (m : Memory)
    (program : List UInt8) (tokens : List Script.Token) : Prop where
  /-- The first nonempty read allocates its exact payload size. -/
  reader : Payload.Runtime p live response (bias + coreAMD64EvalScriptBase) sp low
    ⟨bias + coreAMD64EvalScriptBase, r, f, m, fs⟩
  /-- The initial copy uses one header and one payload allocation. -/
  first : ∀ token rest, tokens = token :: rest →
    Allocations p live response (bias + coreAMD64EvalScriptBase) sp low token.data.length
      ⟨bias + coreAMD64EvalScriptBase, r, f, m, fs⟩ ∧
    Library p live response bias fn sp low err r m token.data.length
  /-- A larger payload needs replacement storage and release of the old reader. -/
  growth : ∀ h call,
    History p live response bias fn sp low fs data stop program
      ⟨bias + coreAMD64EvalScriptBase, r, f, m, fs⟩ h →
    Current p live r m (bias + coreAMD64EvalScriptBase) low sp fs err ret stop h →
    Invoke p (bias + coreAMD64EvalScriptBase) sp fs stop h call →
    h.cap < (Output.payload h.rest).length →
    Growth p (occupied live h.array h.count h.items) response
      (bias + coreAMD64EvalScriptBase) sp low h.buf h.cap call
  /-- Only the selected array branch requires storage and any bulk transfer. -/
  insert : ∀ h op tail token rest buf s,
    History p live response bias fn sp low fs data stop program
      ⟨bias + coreAMD64EvalScriptBase, r, f, m, fs⟩ h →
    h.rest = op :: tail → Script.Token.read op tail = some (token, rest) →
    Loaded p live response (bias + coreAMD64EvalScriptBase) sp low fs stop h buf
      token.data.length s →
    Decoded p live r m (bias + coreAMD64EvalScriptBase) sp low fs err ret stop h buf token s →
    Inputs p live s.mem r (bias + coreAMD64EvalScriptBase) sp low fs err canary
      data program.length →
    AddRuntime p (inserting live buf (max h.cap token.data.length) h.items)
      response bias fn sp low fs (r 7) h.array buf h.items.length h.count token.data.length s
  /-- The final sized delete may overwrite the reader and retired helper frame. -/
  cleanup : ∀ h, History p live response bias fn sp low fs data stop program
      ⟨bias + coreAMD64EvalScriptBase, r, f, m, fs⟩ h →
    Current p live r m (bias + coreAMD64EvalScriptBase) low sp fs err ret stop h →
    h.rest = [] →
    Span (fun x => ¬protect live low h.array h.count h.items x) h.buf h.cap →
    Span (fun x => ¬protect live low h.array h.count h.items x) (low + 16) 112 →
    Releases p (protect live low h.array h.count h.items) response
      (bias + coreAMD64EvalScriptBase) sp h.buf h.cap h.state

end Sequence

end BtcLean.Impl.ISA.X86.Eval.Payload
