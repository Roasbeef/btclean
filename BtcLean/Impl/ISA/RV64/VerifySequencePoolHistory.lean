import BtcLean.Impl.ISA.RV64.VerifySequencePoolAddresses

/-!
  # Pool layout throughout the checked push history

  The reached path starts with a resetting allocation. Each edge
  appends exactly one item, retaining the chronological list. The
  bounds on the resulting items therefore constrain each earlier
  allocation without restricting the external response contract.

  Checked claims:
  * The private index equals the occupied depth at every bounded prefix.
  * The current array and reader addresses correspond to their capacities.
  * Earlier payloads and the caller remain below the next payload slot.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySequencePool

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open StackItems (Items withItems)

open SequencePool
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.EvalImages
open VerifyWitness (allocate)
open Eval.Numeric (ViaNew)

variable {keep live : Word → Prop} {s t u : State} {top ptr link : Word}
  {d n count cap : Nat}

open Eval.Payload.Spare (ViaCopy)
open Eval.Payload.Sequence (Point Reached Edge Place)

variable {items : Items} {sp dst src buf array old base : Word}

variable {next : Nat}

variable {x y : Point} {bytes program : List UInt8} {tokens : List Script.Token}

/-- The reached capacities determine the addresses of the two arrays,
and the private depth identifies the next available payload slot. -/
def Layout (live : Word → Prop) (x : Point) : Prop :=
  Earlier live x.items ∧ x.array = headers x.count ∧ x.count ≤ 2000 ∧
    x.buf = reader x.cap ∧ x.cap ≤ 520 ∧ index x.state.mem = x.items.length

/-- The first insertion establishes the pool layout independently of
all preexisting private state. -/
theorem start (low : Low live)
    (alloc : Eval.Payload.Allocated permissions live respond coreRV64EvalScriptBase sp
      buf bytes.length s t)
    (copy : Eval.Payload.Insertion permissions live respond coreRV64EvalScriptBase
      0x5300 sp buf array ptr bytes.length t u)
    (size : bytes.length ≤ 520) :
    Layout live ⟨[(ptr, bytes)], array, 1, buf, bytes.length, u⟩ := by
  obtain ⟨slot, out, mark⟩ := first copy
  subst ptr
  exact ⟨low.empty.append (by decide) size, slot, (by decide : 1 ≤ 2000),
    (readerAddress alloc size).1,
    size, mark⟩

private theorem advance
    (path : Relation.ReflTransGen (Edge permissions live respond coreRV64EvalScriptBase 0x5300 sp)
      x y)
    (init : x.items.length ≤ 1001 → (∀ b ∈ x.items.map Prod.snd, b.length ≤ 520) → Layout live x)
    (small : y.items.length ≤ 1001) (legal : ∀ b ∈ y.items.map Prod.snd, b.length ≤ 520) :
    Layout live y := by
  induction path with
  | refl => exact init small legal
  | @tail before after _ edge ih =>
    obtain ⟨ptr, bytes, state, _, step, _, push, order, cap⟩ := edge
    rw [order, List.length_append, List.length_singleton] at small
    rw [order, List.map_append, List.map_singleton] at legal
    have depth : before.items.length ≤ 1000 := by omega
    have size : bytes.length ≤ 520 := legal bytes (List.mem_append_right _ (by simp))
    obtain ⟨early, old, bound, source, prev, mark⟩ :=
      ih (by omega) (fun b h => legal b (List.mem_append_left _ h))
    rw [source] at step
    obtain ⟨buffer, same⟩ := read step size
    rw [old] at push
    obtain ⟨slot, limit, addr, recorded⟩ := place push (same.trans mark) depth bound
    rw [addr] at order
    rw [Layout, order, cap, List.length_append, List.length_singleton]
    exact ⟨early.append depth size, slot, limit, buffer, max_le prev size, recorded⟩

/-- Every represented bounded prefix fixes the reached pool state. -/
theorem reached (low : Low live)
    (path : Reached permissions live respond coreRV64EvalScriptBase 0x5300 sp s
      items array count buf cap t)
    (small : items.length ≤ 1001) (legal : ∀ b ∈ items.map Prod.snd, b.length ≤ 520) :
    Earlier live items ∧ array = headers count ∧ count ≤ 2000 ∧
      buf = reader cap ∧ cap ≤ 520 ∧ index t.mem = items.length := by
  obtain ⟨_, _, _, bytes, _, _, _, alloc, copy, run, steps⟩ := path
  refine advance steps ?_ small legal
  intro _ valid
  obtain ⟨early, old, bound, source, prev, mark⟩ :=
    start low alloc copy (valid bytes (by simp))
  exact ⟨early, old, bound, source, prev, (unchanged run).trans mark⟩

end BtcLean.Impl.ISA.RV64.VerifySequencePool
