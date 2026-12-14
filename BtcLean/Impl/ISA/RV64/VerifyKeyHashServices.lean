import BtcLean.Impl.ISA.RV64.VerifyDupPool
import BtcLean.Impl.ISA.RV64.VerifyUnlockFixture
import BtcLean.Impl.ISA.RV64.EvalDupStep

/-!
  # The RV64 Core pool after two unlocking pushes

  The first two insertions leave a full allocation. The
  temporary can reuse the released reader address while
  both original vectors and the array remain protected.

  Checked claims:
  * Two pushes leave the original stack at capacity two.
  * The deterministic pool supplies every reached service
    for duplicating the top of that stack.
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

private theorem earlyCapacity
    (path : Relation.ReflTransGen (Edge permissions live respond coreRV64EvalScriptBase 0x5300 sp)
      x y)
    (one : x.items.length = 1) (first : x.count = 1) :
    0 < y.items.length ∧ (y.items.length ≤ 2 → y.count = y.items.length) := by
  induction path with
  | refl => exact ⟨by omega, fun _ => first.trans one.symm⟩
  | @tail before after _ edge ih =>
    obtain ⟨_, _, _, _, _, _, ⟨_, insert, _⟩, order, _⟩ := edge
    rw [order, List.length_append, List.length_singleton]
    refine ⟨by omega, fun small => ?_⟩
    rw [ite_eq_left (ih.2 (by omega)).symm] at insert
    have := insert.1
    omega

/-- For exactly two unlocking items, the original script execution
forces the two-slot allocation and both concrete pool bounds. -/
theorem pairLayout {tokens : List Script.Token}
    (low : Low live)
    (pushed : Verify.SequencePushed permissions live respond 0 0x5300 sp
      array count items tokens s t)
    (size : items.length = 2)
    (legal : ∀ b ∈ items.map Prod.snd, b.length ≤ 520) :
    count = 2 ∧ Earlier live items ∧ array = headers 2 := by
  obtain ⟨⟨_, _, ⟨_, _, _, path, _, _⟩, _⟩, _⟩ := pushed
  obtain ⟨early, slot, _⟩ := reached low path (by omega) legal
  obtain ⟨_, _, _, _, _, _, _, _, _, _, history⟩ := path
  have cap : count = 2 := ((earlyCapacity history rfl rfl).2 size.le).trans size
  exact ⟨cap, early, cap ▸ slot⟩

open Eval.Payload.Sequence (protect retain)

/-- The original two-item layout supplies the temporary allocation,
both growth allocations, memmove responses and both releases at
the reached calls. -/
theorem pairServices {bytes : List UInt8}
    (early : Earlier live items) (size : items.length = 2) (slot : array = headers 2)
    (pos : 0 < bytes.length) (bound : bytes.length ≤ 520) :
    Eval.Dup.Services permissions live respond coreRV64EvalScriptBase 0x5300
      sp dst array ptr items bytes s := by
  rw [← size] at slot
  subst array
  refine ⟨?_, fun _ => moves _, ?_⟩
  · intro call _ pc _ _ _ _ ra arg
    exact ⟨_, dupReply pc ra arg bound, VerifyPairExample.allocated ..,
      reader_fresh access (early.belowReader (by omega) (by omega : items.length ≤ 2000))
        (by decide : 0 ≤ 520) pos (by omega)⟩
  intro dest t path
  obtain ⟨_, _, alloc, _⟩ := path
  obtain rfl := dupAddress alloc bound
  obtain ⟨header, payload, release⟩ := growAt early (by omega) bound bound sp t
  exact ⟨⟨header, payload, fun _ _ _ => moves _, release⟩,
    fun _ _ _ _ _ => dupReleases _ _ _ _ _⟩

end BtcLean.Impl.ISA.RV64.VerifySequencePool
