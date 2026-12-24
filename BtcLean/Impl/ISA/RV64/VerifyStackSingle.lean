import BtcLean.Impl.ISA.RV64.VerifyStackOpcode
import BtcLean.Impl.ISA.RV64.VerifyStackSources
import BtcLean.Impl.ISA.RV64.VerifyStackRegion

/-!
  # The stack after one unlocking push

  A P2PK input supplies one signature. Its push allocates an array with one
  slot, so the key of the locking script makes the array grow to two slots.

  Checked claims:
  * One nonempty push leaves one item in an array of capacity one.
  * The next push moves the item to the array with two slots.
  * Both payloads and the array have their places in the pool.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.StackBackup

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open Eval.Payload.Sequence (Reached Edge)
open VerifySequencePool (permissions respond)
open VerifySequenceFixture (live)
open SequencePool (headers payload Earlier)
open StackItems (Items)
open BtcLean.Script (Flags)

set_option maxRecDepth 65536

variable {s t z : State} {sig program : List UInt8} {flags : Flags} {code : UInt8}
  {signature token : Script.Token} {array fresh p q : Word} {capacity count room cap : Nat}
  {items : Items}

/-- A sequence of pushes that leaves one item has made one push. -/
theorem singleCapacity {keep : Word → Prop} {reply : State → Option State} {base fn stk buf : Word}
    {item : Word × List UInt8}
    (path : Reached permissions keep reply base fn stk s [item] array count buf cap t) :
    count = 1 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, steps⟩ := path
  rcases Relation.ReflTransGen.cases_tail steps with same | ⟨before, early, edge⟩
  · cases same
    rfl
  have pos : 0 < before.items.length := by
    clear edge steps
    induction early with
    | refl => simp
    | tail _ edge _ =>
      obtain ⟨_, _, _, _, _, _, _, order, _⟩ := edge
      rw [order]
      simp
  obtain ⟨_, _, _, _, _, _, _, order, _⟩ := edge
  have := congrArg List.length order
  simp at this
  simp [this] at pos

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The unlocking push leaves one item and no spare slot. -/
theorem AtLock.single (h : AtLock flags sig program [signature] array capacity items t) :
    ∃ p, items = [(p, signature.data)] ∧ capacity = 1 := by
  obtain ⟨u, first, _⟩ := h.path
  obtain ⟨⟨ptr, data⟩, rest, rfl, same, done⟩ := List.map_eq_cons_iff.mp first.order
  obtain rfl := List.map_eq_nil_iff.mp done
  change data = signature.data at same
  subst same
  obtain ⟨_, _, _, ⟨_, _, ⟨_, _, _, path, _, _⟩, _⟩, _⟩ := first.path
  exact ⟨ptr, rfl, singleCapacity path⟩

omit supplied in
/-- The growing push puts the two operands and the array in the pool. -/
theorem Handled.layout
    (h : Handled items array capacity program token code fresh q room t z)
    (full : capacity = items.length) (early : Earlier live items) (place : array = headers capacity)
    (small : items.length ≤ 1000) (bound : token.data.length ≤ 520) :
    fresh = headers room ∧ room = 2 * items.length ∧ q = payload items.length ∧
      Earlier live (items ++ [(q, token.data)]) := by
  obtain ⟨_, _, _, _, ⟨_, push, _⟩, _⟩ := h.path
  subst full place
  rw [ite_eq_left rfl] at push
  obtain ⟨rfl, path⟩ := push
  obtain ⟨addr, out, _⟩ := VerifySequencePool.full (by simpa using path) small
  exact ⟨addr, rfl, out, out ▸ early.append small bound⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.StackBackup
