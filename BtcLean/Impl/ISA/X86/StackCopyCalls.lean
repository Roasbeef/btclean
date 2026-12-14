import BtcLean.Impl.ISA.X86.StackCopy
import BtcLean.Impl.ISA.X86.StackCopyTransfer
import BtcLean.Impl.ISA.X86.EvalSerialize

/-!
  # External calls in a nonempty x86-64 stack insertion

  Two allocations provide the element header and its byte buffer.
  For two or more bytes the helper also calls the resolved copy
  import. These contracts describe requests and responses at actual
  machine states. None specifies a Script result.

  Checked claims:
  * The second allocation protects every old live byte and every
    byte of the first allocation.
-/

namespace BtcLean.Impl.ISA.X86.StackCopy

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.X86.VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {r regs : Nat → Word} {f : Flags} {m heap out : Memory}
  {base bias sp fs canary fresh ptr buf fn : Word} {n : Nat}
  {live : Word → Prop} {response : State → Option State}


open BtcLean.Impl.ISA.SpendImages
open Eval.Numeric (ViaNew)

/-- The first allocation stays live through the second call and the copy. -/
def withHeader (live : Word → Prop) (fresh x : Word) : Prop :=
  live x ∨ (x - fresh).toNat < 24

/-- Every earlier live range remains live with the element header. -/
theorem priorLive {a : Word} {k : Nat} (fresh : Word) (span : Span live a k) :
    Span (withHeader live fresh) a k :=
  span.mono (fun _ h => .inl h)

/-- The first allocation contributes all 24 bytes to the live set. -/
theorem elementLive (space : StackMove.Allocation live p fresh) :
    Span (withHeader live fresh) fresh 24 := by
  refine ⟨space.2.1.1, ?_⟩
  intro i hi
  right
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega)]
  exact hi

/-- The second call supplies a fresh readable and writable user buffer. -/
def DataAllocation (live : Word → Prop) (p : Permissions) (ptr : Word) (n : Nat) : Prop :=
  Heap.Fresh live (fun a => a.toNat < 2 ^ 47 ∧ p.readable a)
    (fun a => a.toNat < 2 ^ 47 ∧ p.writable a) 0 0 ptr n

/-- The second allocator request is reached after allocating the header.
The runtime preserves both the header and the caller's live bytes. -/
def DataRuntime (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (base sp : Word) (n : Nat) (start : State) : Prop :=
  ∀ fresh first call,
    ViaNew p live response (base + 0x33d460) (base + 540) sp 24 fresh start first →
    StackMove.Allocation live p fresh → CheckedTrace p first call →
    call.pc = base + 0x33d460 → Mapped call.pc coreAMD64OperatorNew call.mem →
    UserSpan p.executable call.pc coreAMD64OperatorNew.size → call.regs 4 = sp →
    sp.toNat % 16 = 8 → readLE call.mem sp 8 = base + 206 → call.regs 7 = word n →
    0 < n → n ≤ 520 →
    ∃ back, response call = some back ∧ GetOp.Resumes (withHeader live fresh) call back ∧
      DataAllocation (withHeader live fresh) p (back.regs 0) n

/-- A bulk copy uses the resolved import and keeps its jump slot live. -/
def Bulk (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (bias fn sp : Word) (n : Nat) (m : Memory) : Prop :=
  1 < n → Memmove.Resolved p bias fn m ∧
    Span live (bias + coreAMD64MemmovePLTBase) coreAMD64MemmovePLT.size ∧
    DisjointRead sp 112 (bias + coreAMD64MemmovePLTBase) coreAMD64MemmovePLT.size ∧
    Span live (bias + coreAMD64MemmoveSlot) 8 ∧
    DisjointRead sp 112 (bias + coreAMD64MemmoveSlot) 8 ∧
    ∀ header, StackMove.Allocation live p header →
      Memmove.Runtime p (withHeader live header) fn response

/-- The two checked allocation paths record the actual call and return sites. -/
def Both (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (base sp fresh ptr : Word) (n : Nat) (s t : State) : Prop :=
  ∃ first, ViaNew p live response (base + 0x33d460) (base + 540) sp 24 fresh s first ∧
    ViaNew p (withHeader live fresh) response (base + 0x33d460) (base + 206) sp
      (word n) ptr first t

/-- Copying one byte takes a checked trace. Longer inputs make a single
library call with the same source, destination, length and stack. -/
def ViaCopy (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (base fn sp buf ptr : Word) (n : Nat) (s t : State) : Prop :=
  if n = 1 then CheckedTrace p s t else
    ∃ back, Memmove.Via p live response fn (base + 272) sp buf ptr n s back ∧
      CheckedTrace p back t

/-- The insertion uses two allocations followed by the selected copy. -/
def Calls (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (base fn sp buf fresh ptr : Word) (n : Nat) (s u : State) : Prop :=
  ∃ second, Both p live response base sp fresh ptr n s second ∧
    ViaCopy p (withHeader live fresh) response base fn sp buf ptr n second u

/-- The caller observes one vector containing the original bytes and
retains its registers and disjoint live reads. -/
def Filled (live : Word → Prop) (r : Nat → Word) (sp fs fresh ptr : Word)
    (m : Memory) (bytes : List UInt8) (t : State) : Prop :=
  t.pc = readLE m (r 4) 8 ∧ t.fsBase = fs ∧ GetOp.Restored r t.regs ∧
  Output.Header t.mem (r 7) fresh (fresh + 24) (fresh + 24) ∧
  Output.Holds t.mem fresh ptr (ptr + word bytes.length) bytes ∧
  ∀ a j, Span live a j → DisjointRead sp 112 a j → DisjointRead (r 7) 24 a j →
    readLE t.mem a j = readLE m a j

end BtcLean.Impl.ISA.X86.StackCopy
