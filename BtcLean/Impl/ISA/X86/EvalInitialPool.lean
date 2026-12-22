import BtcLean.Impl.ISA.X86.EvalInitialPublished
import BtcLean.Impl.ISA.X86.VerifySequencePoolRuntime
import BtcLean.Impl.ISA.Spend.EmptySignaturePush

/-!
  # Reserving the null signature slot on x86-64

  The OP_0 helper requests just the header. Reserve the first index
  in the allocator's private word at that request. No payload is
  allocated there. Every subsequent call uses the ordinary pool.

  Checked claims:
  * A one-slot allocation returns the original array with a private count of one.
  * Reader and growth replies protect the occupied null slot.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Payload.Initial

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open StackCopy (DataAllocation)
open StackItems (Items withItems withRegion Contents Backed)
open Numeric (LiveExit handler_eq transfer childGap stackAfterRead)
open Sequence
open Verify.SequencePool (permissions live respond Supply lower access move give)
open Core.SequencePool (Earlier reader headers payload)
open VerifyWitness (sp low resume)
open VerifyPairExample (resumed)
open BtcLean.Impl.ISA.SpendImages

set_option maxRecDepth 65536

variable {p : Permissions} {m heap out : Memory} {f : Flags}
  {r regs : Nat → Word}
  {base bias fn fs canary stack old array ptr buf a err ret data stop current : Word}
  {op : UInt8} {tail rest bytes : List UInt8} {token : Script.Token}
  {n d cap k count : Nat} {items : Items} {tokens : List Script.Token}
  {s t u : State} {response : State → Option State}
  {suffix program : List UInt8} {loop call : State} {site cursor : Word}


/-- One physical header and one reserved index leave the first payload slot unused. -/
def reserved (s : State) : State :=
  { VerifyWitness.resume s (headers 1) with mem := (give s 0).mem }

/-- Only a one-header request at the linked stack-copy site reserves the null index. -/
def reserve (s : State) : Option State :=
  if s.pc = coreAMD64OperatorNewBase ∧
      readLE s.mem (s.regs 4) 8 = coreAMD64StackCopyBase + 540 ∧ s.regs 7 = 24 then
    some (reserved s)
  else none

private theorem reserveAt (pc : s.pc = coreAMD64OperatorNewBase) (top : s.regs 4 = stack)
    (ret : readLE s.mem stack 8 = coreAMD64StackCopyBase + 540) (arg : s.regs 7 = 24) :
    reserve s = some (reserved s) := by
  rw [reserve, ite_eq_left ⟨pc, top ▸ ret, arg⟩]

/-- The empty item receives fresh space for exactly its three null pointers. -/
theorem initialArray (s : State) :
    StackCopy.Runtime permissions live reserve (coreAMD64EvalScriptBase + 1094 + -0x677e6)
      (low + 16) s := by
  have space : Core.SequencePool.Reserved 0 live :=
    fun _ h => lower.empty.reserve (cap := 0) (by decide) _ (.inl (.inl h))
  intro call _ pc _ _ top _ link arg
  exact ⟨_, reserveAt pc top link arg,
    ⟨rfl, rfl, rfl, (resumed live call (headers 1)).2.2.2.1,
      (Verify.SequencePool.give_keeps space (by decide) call).2.2.2.2⟩,
    StackItems.restrictFresh (lower.firstHeader access (cap := 0) (by decide))
      (fun _ h => .inl h)⟩

/-- The reached empty insertion reserves the first index and preserves the copy import. -/
theorem firstAddress (h : Supply s.mem 0)
    (via : Eval.Copy.Via permissions live reserve (coreAMD64EvalScriptBase + 1094) low
      array s t) :
    array = headers 1 ∧ Supply t.mem 1 := by
  obtain ⟨call, back, trace, pc, _, _, top, link, arg, reply, _, value, path⟩ := via
  rw [reserveAt pc top link arg, Option.some.injEq] at reply
  subst back
  exact ⟨value.symm, Supply.path (s := reserved call)
    ((h.path trace).give (s := call) (by decide)) path⟩

/-- All earlier payloads are below the next index because the null slot has no bytes. -/
theorem earlierZero : Earlier live [(0, [])] := by
  rw [Core.SequencePool.Earlier, withZero]
  exact fun a h => (lower a h).trans_le (Nat.le_add_right ..)

/-- The key receives a fresh reader buffer disjoint from the occupied null slot. -/
theorem keyReader (s : State) :
    Payload.Runtime permissions (withRegion live (headers 1) 24) respond
      coreAMD64EvalScriptBase sp low s := by
  have safe := earlierZero.belowReader (count := 1) (by decide) (by decide)
  rw [withZero] at safe
  intro call _ pc _ top link n pos bound arg
  exact ⟨_, Verify.SequencePool.readAt pc top link arg bound, resumed _ _ _,
    Core.SequencePool.reader_fresh (cap := 0) access safe (by decide) pos bound⟩

/-- A full one-slot array with a null element has the usual doubling and copy services. -/
theorem keyInsert (h : Supply s.mem 1) (size : n ≤ 520) :
    FullRuntime permissions (inserting live (reader n) n [(0, [])]) respond
      0 move sp low 0x6000 stack (headers 1) (reader n) 1 n s := by
  intro call trace _
  exact Verify.SequencePool.fullAt (h.path trace) earlierZero (by decide) size size

/-- The key is placed at index one and a two-slot array replaces the old array. -/
theorem secondAddress (h : Supply s.mem 1)
    (path : FullVia permissions (inserting live (reader n) n [(0, [])]) respond
      0 move sp low 0x6000 stack (headers 1) array (reader n) ptr 1 n s t) :
    array = headers 2 ∧ ptr = payload 1 ∧ Supply t.mem 2 := by
  obtain ⟨call, back, trace, _, via, done⟩ := path
  obtain ⟨slot, addr, after⟩ := (h.path trace).grew (by decide) via
  exact ⟨slot, addr, after.path done⟩

end BtcLean.Impl.ISA.X86.Eval.Payload.Initial
