import BtcLean.Impl.ISA.RV64.VerifySequencePoolIndex

/-!
  # Recovering the next storage layout from linked insertions

  The first insertion writes the private index before using it.
  Later insertions either repeat that initialization from a growth
  request or use the existing private word for an in-place append.

  Checked claims:
  * The first insertion allocates the initial array and payload.
  * The reached full and spare paths update the index once and
    return the expected array and payload addresses.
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

/-- The initial stack copy establishes depth one at the helper return. -/
theorem first (path : Eval.Payload.Insertion permissions keep respond coreRV64EvalScriptBase
    0x5300 sp buf array ptr n s t) :
    array = headers 1 ∧ ptr = payload 0 ∧ index t.mem = 1 := by
  obtain ⟨_, _, ⟨_, ⟨_, header, data⟩, copiedPath⟩, run, _, step⟩ := path
  obtain ⟨addr, mark⟩ := headerAddress (count := 1) header (by decide)
  obtain ⟨out, more⟩ := dataAddress (d := 0) data (.inl rfl) mark (by decide)
  exact ⟨addr, out, (unchanged (run.tail step)).trans ((copied copiedPath).trans more)⟩

/-- Full insertion determines the doubled array and the new payload.
Copy, relocation and release do not overwrite the advanced index. -/
theorem full (path : Eval.Payload.Full.Via permissions keep respond coreRV64EvalScriptBase
    0x5300 old array buf ptr d n s t) (small : d ≤ 1000) :
    array = headers (2 * d) ∧ ptr = payload d ∧ index t.mem = d + 1 := by
  obtain ⟨_, _, _, _, calls, tail⟩ := path
  obtain ⟨_, _, _, load, ⟨_, req, reply, _⟩, run, _, step⟩ := calls
  obtain ⟨_, _, ⟨_, header, data⟩, copiedPath, relocated, _⟩ := load
  obtain ⟨addr, mark⟩ := largerAddress header small
  obtain ⟨out, more⟩ := dataAddress data (.inl rfl) mark small
  have kept := (unchanged (relocated.trans req.1)).trans ((copied copiedPath).trans more)
  exact ⟨addr, out, (unchanged ((run.tail step).trans tail)).trans
    ((deleted req.2.1 reply).trans kept)⟩

/-- An insertion with room uses the current depth, without a new header request. -/
theorem spare (path : Eval.Payload.Spare.Via permissions keep respond coreRV64EvalScriptBase
    0x5300 sp array buf ptr count n s t) (mark : index s.mem = d) (small : d ≤ 1000) :
    ptr = payload d ∧ index t.mem = d + 1 := by
  obtain ⟨_, _, data, copiedPath, run⟩ := path
  obtain ⟨out, more⟩ := dataAddress data (.inr rfl) mark small
  exact ⟨out, (unchanged run).trans ((copiedSpare copiedPath).trans more)⟩

/-- Either branch extends the occupied prefix with the next slot and
leaves the array at its address for the resulting capacity. -/
theorem place (path : Place permissions keep respond coreRV64EvalScriptBase
    0x5300 (headers count) array buf ptr d count next n s t)
    (mark : index s.mem = d) (small : d ≤ 1000) (bound : count ≤ 2000) :
    array = headers next ∧ next ≤ 2000 ∧ ptr = payload d ∧ index t.mem = d + 1 := by
  obtain ⟨_, push, tail⟩ := path
  split at push
  · obtain ⟨rfl, path⟩ := push
    obtain ⟨addr, out, more⟩ := full path small
    exact ⟨addr, by omega, out, (unchanged tail).trans more⟩
  obtain ⟨rfl, rfl, _, path⟩ := push
  obtain ⟨out, more⟩ := spare path mark small
  exact ⟨rfl, bound, out, (unchanged tail).trans more⟩

end BtcLean.Impl.ISA.RV64.VerifySequencePool
