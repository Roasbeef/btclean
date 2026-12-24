import BtcLean.Impl.ISA.X86.EvalInitialPool
import BtcLean.Impl.ISA.X86.EvalEmptyFinish

/-!
  # Runtime service for an empty public key on x86-64

  The second insertion doubles a one-slot array. Since a null key takes
  no payload, the array response also reserves the unused second index.
  Later allocations then follow the same numbering as for a nonempty key.

  Checked claims:
  * The request for 48 bytes receives a fresh two-slot array.
  * The counter has advanced to two when the insertion returns.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Payload.Initial

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open StackItems (Items withItems withRegion)
open Sequence
open Verify.SequencePool (permissions live respond Supply lower access move give)
open Core.SequencePool (Earlier reader headers payload)
open VerifyWitness (sp low)
open VerifyPairExample (resumed)
open BtcLean.Impl.ISA.SpendImages

set_option maxRecDepth 65536

variable {m : Memory} {f : Flags} {r : Nat → Word} {err canary ret data stop stack array : Word}
  {op firstOp : UInt8} {program bytes : List UInt8} {signature : Script.Token} {cap : Nat}
  {items : Items} {s t : State}

/-- A 48-byte header request at the linked stack-copy site returns the
two-slot array and reserves index one. Other calls use the usual service. -/
def reserveKey (s : State) : Option State :=
  if s.pc = coreAMD64OperatorNewBase ∧
      readLE s.mem (s.regs 4) 8 = coreAMD64StackCopyBase + 540 ∧ s.regs 7 = 48 then
    some { VerifyWitness.resume s (headers 2) with mem := (give s 1).mem }
  else respond s

private theorem reserveKeyAt (pc : s.pc = coreAMD64OperatorNewBase) (top : s.regs 4 = stack)
    (link : readLE s.mem stack 8 = coreAMD64StackCopyBase + 540) (arg : s.regs 7 = 48) :
    reserveKey s = some { VerifyWitness.resume s (headers 2) with mem := (give s 1).mem } := by
  rw [reserveKey, ite_eq_left ⟨pc, top ▸ link, arg⟩]

/-- A sized delete has the ordinary memory-preserving reply. -/
theorem reserveKey_delete (pc : s.pc = coreAMD64SizedDeleteBase) :
    reserveKey s = some (VerifyWitness.resume s 0) := by
  rw [reserveKey, ite_eq_right, Verify.SequencePool.deleteAt pc]
  rw [pc]
  exact fun h => absurd h.1 (by decide)

/-- A stack of one item at any legal reader capacity has the array and
release services for its empty second item. -/
theorem keyService (depth : items.length = 1) (early : Earlier live items)
    (small : cap ≤ 520) (s : State) :
    NullService permissions (inserting live (reader cap) cap items) reserveKey 0 low
      (headers 1) 1 s := by
  have space := (early.reserve small).array (count := 1) (by decide)
  rw [depth] at space
  have fresh := early.arrayFresh access (by omega) small (d := 1) (count := 2) (by decide) le_rfl
  intro call _
  constructor
  · intro request _ pc _ _ top _ link arg
    exact ⟨_, reserveKeyAt pc top link arg,
      ⟨rfl, rfl, rfl, (resumed live request (headers 2)).2.2.2.1,
        (Verify.SequencePool.give_keeps space (by decide) request).2.2.2.2⟩, fresh⟩
  rintro _ _ request ⟨_, pc, _⟩
  exact ⟨_, reserveKey_delete pc, resumed _ _ _⟩

/-- The empty insertion installs the two-slot array and leaves the
counter at the number of occupied slots. -/
theorem keyAddress {keep : Word → Prop} (h : Supply s.mem 1)
    (path : NullVia permissions keep reserveKey 0 sp low 0x6000 stack (headers 1) array 1 s t) :
    array = headers 2 ∧ Supply t.mem 2 := by
  obtain ⟨call, back, trace, _, ⟨moved, released, before, ⟨mid, alloc, move⟩, delete, run, _,
    step⟩, tail⟩ := path
  obtain ⟨request, reply, start, pc, _, _, top, link, arg, answer, _, value, rest⟩ := alloc
  rw [reserveKeyAt pc top link arg, Option.some.injEq] at answer
  subst reply
  obtain ⟨done, ⟨last, site, _⟩, freed, _⟩ := delete
  rw [reserveKey_delete site, Option.some.injEq] at freed
  subst released
  have given : Supply (give request 1).mem 2 := ((h.path trace).path start).give (by decide)
  have installed := Supply.path
    (s := { VerifyWitness.resume request (headers 2) with mem := (give request 1).mem })
    given ((rest.trans move).trans last)
  exact ⟨value.symm, (Supply.path (s := VerifyWitness.resume done 0) installed
    (run.tail step)).path tail⟩

end BtcLean.Impl.ISA.X86.Eval.Payload.Initial
