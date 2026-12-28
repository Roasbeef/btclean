import BtcLean.Impl.ISA.X86.ModelTaprootSupplies
import BtcLean.Impl.ISA.X86.TagHashRuns

/-!
  # The linked TaggedHash in one example memory on x86-64

  TaggedHash needs its own code, the table of tag hashes, the SHA-256 methods and
  the runtime. The memory and the library of the example meet these premises.

  Checked claims:
  * In the example, every run of the linked code of TaggedHash does what the
    Taproot code needs.
-/

namespace BtcLean.Impl.ISA.X86.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.WitnessFixture (Room)

set_option maxRecDepth 65536

variable {body : TxBody} {i : Nat} {input : TxIn} {pk : List UInt8} {items : List (List UInt8)}
  {outs : List TxOut} {amount : Word} {most depth fee : Nat}

private theorem tagged_sub : ∀ t ∈ TagHash.codes, t ∈ code := by
  unfold TagHash.codes
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [code, tagging, keySpend, OpCheckSig.texts, HashDriver.texts, Wire.texts,
      Wire.lendTexts]

/-- The example memory holds the linked TaggedHash and a table of tag hashes, and its library
serves the calls. -/
theorem tags_loaded (l : Fits body i input [] pk) (r : Room ledge items) (large : 32 ≤ most) :
    TagHash.Needs permissions linkedLibrary heap 1192 most Stored
      (minted body i input pk items outs amount) := by
  have runtime := services (d := 1192) le_rfl
  have calls := runtime.signing Stored (minted body i input pk items outs amount)
  have constant {t : Word × Array (BitVec 8)} (mem : t ∈ data) :=
    tap_constants (outs := outs) (amount := amount) l r mem
  have cell : Span (fun x => permissions.readable x ∧ Rooted x) btcdAMD64PrecomputedTags 8 :=
    Low.root (by unfold Low; decide) (by decide) (by decide)
  have same (x : Word) (h : Rooted x) := minted_rooted (body := body) (i := i) (input := input)
    (pk := pk) (outs := outs) (amount := amount) r h
  have zero := constant (t := (btcdAMD64ZeroValue, Array.replicate 1024 0))
    (by simp [data, tagData])
  exact {
    user := user
    code := fun t mem => tap_texts l r (tagged_sub t mem)
    sha := runtime.sums.deeper le_rfl large
    makes := calls.makes
    copies := calls.copies
    looks := Services.look_services.guarded.joined walled user
    hash := constant (by simp [data, HashDriver.constants, OpCheckSig.tables])
    type := constant (by simp [data, tagData])
    cell := span_steady cell same
    tags := by
      rw [read_steady cell same, word_loaded l (v := tagTable) (field_mem (by simp [fields]))]
      exact tag_map (fun t mem => constant (by simp [data, tagData, mem]))
        (constant (by simp [data, keyConstants]))
    zero := ⟨by decide, fun j lt => ⟨zero.1.2 j (by simp; omega), zero.2.1.2 j (by simp; omega)⟩⟩ }

/-- So the linked code gives the facts that the Taproot code needs. -/
theorem tags_run (l : Fits body i input [] pk) (r : Room ledge items) (small : most < 2 ^ 60)
    (deep : reach ≤ depth) (price : 64 ≤ fee) :
    TagRuns permissions linkedLibrary heap depth most fee Stored
      (minted body i input pk items outs amount) :=
  (tags_loaded l r le_rfl).runs (le_trans (by decide) deep) (le_trans (by decide) deep) price
      (by omega)

end BtcLean.Impl.ISA.X86.Model
