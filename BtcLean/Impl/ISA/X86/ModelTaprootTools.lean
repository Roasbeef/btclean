import BtcLean.Impl.ISA.X86.ModelHashB
import BtcLean.Impl.ISA.X86.ModelTagHash
import BtcLean.Impl.ISA.X86.ModelWriters

/-!
  # The signature check of the Taproot example on x86-64

  The proof of btcd's Taproot verifier takes facts about the buffer, about the
  wire writers, about TaggedHash and about HashB. In the example the linked code
  of these functions proves the facts. The library serves the Go runtime, the
  SHA-256 digest and the BIP340 package.

  Checked claims:
  * The memory and the library of the example meet the premises about the
    signature check.
-/

namespace BtcLean.Impl.ISA.X86.Model

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.WitnessFixture (Room)
open BtcLean.Impl.ISA.X86.Taproot

set_option maxRecDepth 65536

variable {body : TxBody} {i most : Nat} {input : TxIn} {pk : List UInt8}
  {items : List (List UInt8)} {outs : List TxOut} {amount : Word}

private theorem hash_sub : ∀ t ∈ texts, t ∈ code := by
  unfold texts
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  simp only [code, OpCheckSig.texts, HashDriver.texts, Wire.texts, Wire.lendTexts, Wire.tagTexts,
    engine, native, keySpend, here, List.mem_append, List.mem_cons, true_or, or_true, and_true]

private theorem constant_sub : ∀ t ∈ Taproot.constants, t ∈ data := by
  unfold Taproot.constants
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  simp [data, OpCheckSig.tables, HashDriver.constants, Wire.tagTables, keyConstants]

/-- The code and the library calls of verifyTaprootKeySpend. -/
theorem tap_tools (l : Fits body i input [] pk) (r : Room ledge items) (small : most < 2 ^ 58) :
    BuildTools permissions (Services.loopLibrary arena) heap (costs.stack + 8) Stored
      (minted body i input pk items outs amount) costs.stack (fare most) most := by
  have runtime := (Services.loop_services (p := permissions) usable costs.stack).guarded
  have schnorr := (Services.schnorr_services (p := permissions) (A := arena)
    (depth := costs.stack) (most := most) (fee := fare most)).guarded
  have opcodes := ((loop_image_root l).steady fun _ h =>
    minted_rooted (outs := outs) (amount := amount) r h).signing.opcodes
  have signing := runtime.signing Stored (minted body i input pk items outs amount)
  have kept (x : Word) (h : Rooted x) := minted_rooted (body := body) (i := i) (input := input)
    (pk := pk) (outs := outs) (amount := amount) r h
  have low : ∀ x, Rooted x → Stored x := fun x h => (kept x h).1
  have same := fun x h => (kept x h).2
  have types (k : GoType) : (k.base, k.image) ∈ data := by
    cases k <;> simp [data, constants, descriptors, keyConstants, HashDriver.constants,
      OpCheckSig.tables, Wire.tagTables]
  have large : 64 ≤ fare most ∧ 2 * most + 8199 ≤ fare most := by
    unfold fare
    omega
  exact {
    verify := {
      hash := {
        user := user
        texts := fun t mem => tap_texts l r (hash_sub t mem)
        constants := fun t mem => tap_constants l r (constant_sub t mem)
        types := fun k => tap_constants l r (types k)
        makes := signing.makes
        buffer := (writes_run l small (by decide) large.2).widen low same
        sha := runtime.sums.deeper le_rfl (by change 32 ≤ _; omega)
        wire := (wires_run l (by decide) (by omega)).widen low same
        writers := (writers_run l small).widen low same
        tagged := tags_run l r (by omega) (by decide) large.1
        deep := by decide }
      texts := by
        simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply tap_texts l r <;>
          simp [code, OpCheckSig.texts, HashDriver.texts, native, keySpend, annexed]
      table := tap_constants l r (by simp [data, keyConstants])
      annex := digest_run l r (by omega) (by decide) (by omega)
      schnorr := schnorr
      quiet := ⟨opcodes.barrier, opcodes.off⟩ }
    parse := {
      user := user
      texts := by
        simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
        refine ⟨?_, ?_, ?_, ?_⟩ <;> apply tap_texts l r <;>
          simp [code, OpCheckSig.texts, HashDriver.texts, native, keySpend]
      type := tap_constants l r (by simp [data, OpCheckSig.tables])
      schnorr := schnorr
      errors := Services.error_services signing.boxes }
    text := tap_texts l r (by simp [code, keySpend]) }

end BtcLean.Impl.ISA.X86.Model
