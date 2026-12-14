import BtcLean.Impl.ISA.RV64.EvalPayloadSequencePath
import BtcLean.Impl.ISA.RV64.VerifyPairExampleAllocate

/-!
  # The two RV64 push checkpoints from the reached heap calls

  The ordered payloads determine the number of iterations.
  The allocation links, sizes and returned private tag determine
  both stack addresses. The second reader reuses its original
  byte and the second insertion replaces the full array.

  Checked claims:
  * One reached item identifies the first array, payload and reader.
  * Two reached items identify the replacement array and both payloads.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySequenceExample

open BtcLean.Impl.Btcd.RiscV (State Word)
open BtcLean.Impl.ISA.Core.StackItems (Items)
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open Eval.Payload.Sequence
open VerifyPairExample
open Verify (child)
open VerifyWitness (sp fill)

set_option maxRecDepth 65536

variable {s t : State} {items : Items} {array buf : Word} {count cap : Nat}

private theorem nonempty {x y : Point}
    (path : Relation.ReflTransGen
      (Edge permissions live respond coreRV64EvalScriptBase 0x5300 (child sp)) x y)
    (start : x.items ≠ []) : y.items ≠ [] := by
  rcases path.cases_tail with rfl | ⟨_, _, step⟩
  · exact start
  obtain ⟨_, _, _, _, _, _, _, added, _⟩ := step
  simp [added]

private theorem frame {keep : Word → Prop} {stack link size ptr : Word}
    (h : Eval.Numeric.ViaNew permissions keep respond coreRV64OperatorNewBase link
      stack size ptr s t) : stack = child sp + -112 := by
  obtain ⟨call, back, _, pc, _, _, top, _, _, reply, _⟩ := h
  suffices stack = child sp + -112 ∧ allocation call = some back from this.1
  simpa [respond, pc, top, show coreRV64OperatorNewBase ≠ fill by decide,
    show coreRV64OperatorNewBase ≠ coreRV64SizedDeleteBase by decide] using reply

/-- The first one-byte item used the concrete reader and filled the first
array with its one-byte payload. -/
theorem one (h : Reached permissions live respond coreRV64EvalScriptBase 0x5300 (child sp)
    s items array count buf cap t) (order : items.map Prod.snd = [[0]]) :
    items = [(0x5800, [0])] ∧ array = 0x5600 ∧ count = 1 ∧ buf = 0x5000 ∧ cap = 1 := by
  obtain ⟨src, old, ptr, bytes, entry, copied, loop, read, insert, _, path⟩ := h
  rcases path.cases_tail with eq | ⟨prev, prior, step⟩
  · cases eq
    change [bytes] = [[0]] at order
    obtain rfl := (List.cons.inj order).1
    obtain ⟨_, _, ⟨_, ⟨_, header, data⟩, _⟩, _⟩ := insert
    obtain ⟨slot, mark⟩ := headerAddress header (.inl rfl)
    have payload := dataAddress mark (.inl rfl) data
    exact ⟨by rw [payload]; rfl, slot, rfl, readerAddress read, rfl⟩
  obtain ⟨_, _, _, _, _, _, _, added, _⟩ := step
  have size := congrArg List.length order
  change items = _ at added
  have pos := List.length_pos_iff.mpr (nonempty prior (by simp))
  simp only [List.length_map, added, List.length_append, List.length_cons, List.length_nil] at size
  omega

/-- The second one-byte item reused the same reader and replaced
the one-slot allocation with a two-slot array. The allocator's tag
distinguishes the two independent one-byte payloads. -/
theorem two (h : Reached permissions live respond coreRV64EvalScriptBase 0x5300 (child sp)
    s items array count buf cap t) (order : items.map Prod.snd = [[0], [1]]) :
    items = [(0x5800, [0]), (0x9600, [1])] ∧ array = 0x9400 ∧ count = 2 ∧
      buf = 0x5000 ∧ cap = 1 := by
  obtain ⟨src, old, ptr, bytes, entry, copied, loop, read, insert, trace, path⟩ := h
  rcases path.cases_tail with eq | ⟨prev, prior, step⟩
  · cases eq
    simp at order
  obtain ⟨addr, data, u, _, next, _, placed, added, room⟩ := step
  change items = prev.items ++ [(addr, data)] at added
  rw [added, List.map_append] at order
  change prev.items.map Prod.snd ++ [data] = [[0]] ++ [[1]] at order
  obtain ⟨first, rfl⟩ := List.append_singleton_inj.mp order
  have before : Reached permissions live respond coreRV64EvalScriptBase 0x5300 (child sp)
      s prev.items prev.array prev.count prev.buf prev.cap prev.state :=
    ⟨src, old, ptr, bytes, entry, copied, loop, read, insert, trace, prior⟩
  obtain ⟨vals, _, depth, reader, size⟩ := one before first
  obtain ⟨_, _, _, reused⟩ := next
  rw [size, Eval.Payload.SecondPath, ite_eq_left (by decide)] at reused
  obtain ⟨_, branch, _⟩ := placed
  rw [vals, depth, ite_eq_left (by decide)] at branch
  obtain ⟨capacity, _, _, _, _, ⟨_, _, _, ⟨_, _, ⟨_, header, payload⟩, _⟩, _⟩, _⟩ := branch
  have top := frame header
  rw [top] at header payload
  obtain ⟨slot, mark⟩ := headerAddress header (.inr rfl)
  have fresh := dataAddress mark (.inr rfl) payload
  rw [size] at room
  exact ⟨by rw [added, vals, fresh]; rfl, slot, capacity, reused.1.trans reader, room⟩

end BtcLean.Impl.ISA.RV64.VerifySequenceExample
