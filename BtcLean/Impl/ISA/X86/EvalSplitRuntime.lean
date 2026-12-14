import BtcLean.Impl.ISA.X86.EvalSplitGrow

/-!
  # Service calls for a one-push script on a full x86-64 stack

  A new script starts with a fresh reader, even when the main
  stack is nonempty. Each service contract after the first read
  applies only to calls reached through the earlier operations.

  The actual append contract includes the resolved memmove binding
  for larger payloads and a sized delete of the previous array.
  The final release covers the reader of this script alone.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Payload.Split

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Tokenizer (word)
open StackCopy (DataAllocation)
open StackItems (Items Owned withItems)
open Sequence (Point Frame Stack occupied protect inserting)

set_option maxRecDepth 65536

variable {p : Permissions} {m heap : Memory} {r : Nat → Word} {f : Flags}
  {base bias sp low fs err ret canary fn old ptr buf data stop fresh cursor : Word}
  {live : Word → Prop} {response : State → Option State} {s t u : State}
  {op : UInt8} {tail bytes rest program : List UInt8} {token : Script.Token}
  {items : Items} {cap count k n : Nat}

/-- The actual linked reader allocates a buffer, then stack growth
moves the earlier items and the checked size test reaches +723. -/
def Added (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (bias fn sp low fs stack old : Word) (items : Items) (buf fresh ptr : Word) (n : Nat)
    (start last : State) : Prop :=
  let base := bias + coreAMD64EvalScriptBase
  ∃ s t,
    Allocated p (occupied live old items.length items) response base sp low buf n start s ∧
    FullVia p (inserting live buf n items) response bias fn sp low fs stack
      old fresh buf ptr items.length n s t ∧
    CheckedTrace p t last ∧ last.pc = base + 723

/-- The checked reader, stack growth and size test precede the
actual reader release, preserving the enlarged stack. -/
def Calls (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (bias fn sp low fs stack old : Word) (items : Items) (fresh ptr : Word)
    (bytes : List UInt8) (start back : State) : Prop :=
  ∃ buf last,
    Added p live response bias fn sp low fs stack old items buf fresh ptr bytes.length start last ∧
    ViaDelete p (protect live low fresh (2 * items.length) (items ++ [(ptr, bytes)]))
      response (bias + coreAMD64EvalScriptBase) sp buf bytes.length last back

/-- Starting with a full array, the reader and growth requests are
served at their linked entry points. No service supplies a verdict. -/
structure Runtime (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (bias fn sp low fs err ret data stop old : Word) (items : Items)
    (r : Nat → Word) (f : Flags) (m : Memory) (token : Script.Token) : Prop where
  /-- The new reader protects the previous stack. -/
  reader : Payload.Runtime p (occupied live old items.length items) response
    (bias + coreAMD64EvalScriptBase) sp low ⟨bias + coreAMD64EvalScriptBase, r, f, m, fs⟩
  /-- The mapped helper has its allocations, any bulk import
  binding and transfer, and the old array release. -/
  grow : ∀ buf s,
    Allocated p (occupied live old items.length items) response (bias + coreAMD64EvalScriptBase)
      sp low buf token.data.length ⟨bias + coreAMD64EvalScriptBase, r, f, m, fs⟩ s →
    Point p live r m low sp fs err ret stop old items.length items buf token.data.length
      (bias + coreAMD64EvalScriptBase + 533) (data + word token.byteSize) 0 token.data s →
    FullRuntime p (inserting live buf token.data.length items) response bias fn sp low fs
      (r 7) old buf items.length token.data.length s
  /-- The sized delete may overwrite the released reader and the
  retired helper frame. The enlarged stack remains protected. -/
  release : ∀ buf fresh ptr last,
    Added p live response bias fn sp low fs (r 7) old items buf fresh ptr token.data.length
      ⟨bias + coreAMD64EvalScriptBase, r, f, m, fs⟩ last →
    let keep := protect live low fresh (2 * items.length) (items ++ [(ptr, token.data)])
    Span (fun x => ¬keep x) buf token.data.length →
    Span (fun x => ¬keep x) (low + 16) 112 →
    Releases p keep response (bias + coreAMD64EvalScriptBase) sp buf token.data.length last

end BtcLean.Impl.ISA.X86.Eval.Payload.Split
