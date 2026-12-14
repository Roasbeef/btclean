import BtcLean.Impl.ISA.RV64.VerifySequenceExampleHistory
import BtcLean.Impl.ISA.RV64.VerifyPairExampleRelease
import BtcLean.Impl.ISA.RV64.EvalPayloadSequenceRuntime

/-!
  # A concrete responder for the RV64 push loop

  Once the first byte is on the stack, only the PUSHDATA1
  payload remains. It fits the reader. The full first slot
  forces an array relocation and a sized delete.

  Checked claims:
  * The general reader, insertion and release contracts hold
    for the two one-byte pushes with the original responder.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySequenceExample

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open VerifyPairExample
open Verify (child)
open VerifyWitness (sp)
open Eval.Payload.Sequence

set_option maxRecDepth 65536

private theorem remaining {items : StackItems.Items} {bytes : List UInt8}
    (pending : Pending PushExample.tokens items bytes) :
    items.map Prod.snd = [[0]] ∧ bytes = [1] := by
  obtain ⟨nonempty, rest, order⟩ := pending
  change [[0], [1]] = items.map Prod.snd ++ bytes :: rest at order
  have size := congrArg List.length order
  simp only [List.length_map, List.length_append, List.length_cons, List.length_nil] at size
  have := List.length_pos_iff.mpr nonempty
  have empty : rest = [] := List.length_eq_zero_iff.mp (by omega)
  subst rest
  exact List.append_singleton_inj.mp order.symm

private theorem full {u : State} (top : u.regs 2 = child sp) :
    InsertHeap permissions (retain live [(0x5800, [0])] 0x5000 1) respond
      coreRV64EvalScriptBase 0x5300 0x5600 0x5000 1 1 1 u := by
  have same : retain live [(0x5800, [0])] 0x5000 1 = buffers := by
    funext x
    apply propext
    simp only [retain, StackItems.withItems, StackItems.withRegion, buffers,
      Eval.Payload.appending, Eval.Payload.withBuffer, List.mem_singleton,
      exists_eq_left, List.length_cons, List.length_nil]
    tauto
  rw [same, InsertHeap, ite_eq_left rfl, top]
  refine ⟨fun larger => False.elim ((Nat.lt_irrefl 1) larger), ?_⟩
  intro regs _ _
  exact ⟨larger _, lastData _, growthRelease _⟩

/-- Every reached request for the five-byte locking program has a
concrete reply. Both payloads fit one byte and the reader is reused. -/
theorem runtime (s : State) :
    Runtime permissions live respond 0 0x5300 (child sp) s PushExample.tokens := by
  refine ⟨readerRuntime s, ?_, ?_, ?_, ?_, ?_⟩
  · intro token tail eq
    change [first, second] = token :: tail at eq
    obtain ⟨rfl, rfl⟩ := List.cons.inj eq
    exact initial s
  · intro token tail eq
    change [first, second] = token :: tail at eq
    obtain ⟨rfl, rfl⟩ := List.cons.inj eq
    exact fun large => False.elim ((Nat.lt_irrefl 1) large)
  · intro items array count buf cap t path _ _ bytes pending growth
    obtain ⟨order, rfl⟩ := remaining pending
    obtain ⟨_, _, _, _, rfl⟩ := one path order
    exact False.elim ((Nat.lt_irrefl 1) growth)
  · intro items array count buf cap t dest bytes u path _ pending read _ top _ _
    obtain ⟨order, rfl⟩ := remaining pending
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := one path order
    obtain ⟨_, _, _, reuse⟩ := read
    rw [Eval.Payload.SecondPath, ite_eq_left (by decide)] at reuse
    rw [reuse.1]
    exact full top
  intro items array count buf cap t path _ order _ _ _ call req
  obtain ⟨_, _, _, rfl, rfl⟩ := two path order
  obtain ⟨_, pc, _, _, link, stack, _, ptr, _, size⟩ := req
  refine ⟨⟨call.regs 1, call.regs, call.mem⟩, ?_, rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  rw [respond, pc, link, stack, ptr, size]
  rfl

end BtcLean.Impl.ISA.RV64.VerifySequenceExample
