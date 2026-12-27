import BtcLean.Impl.ISA.X86.GrowLibrary
import BtcLean.Impl.ISA.X86.ModelTaprootSupplies
import BtcLean.Impl.ISA.X86.WriteLinked

/-!
  # The linked methods of a bytes.Buffer in one example memory on x86-64

  Write and WriteByte need their own code, the code that grows a buffer and the
  runtime. The memory and the library of the example meet these premises.

  Checked claims:
  * In the example, every run of the linked code of Write and WriteByte does what
    the writers and the Taproot code need.
-/

namespace BtcLean.Impl.ISA.X86.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.WitnessFixture (Room)

set_option maxRecDepth 65536

variable {body : TxBody} {i : Nat} {input : TxIn} {pk : List UInt8} {items : List (List UInt8)}
  {outs : List TxOut} {amount : Word} {most depth fee : Nat}

private theorem grown_sub : ∀ t ∈ BufferGrow.texts, t ∈ code := by
  unfold BufferGrow.texts
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [code, growing, hashing, OpCheckSig.texts, HashDriver.texts, Wire.lendTexts]

/-- The example memory holds the code that grows a buffer, and its library serves the calls. -/
theorem growth_loaded (l : Fits body i input [] pk) (r : Room ledge items) :
    BufferGrow.Needs permissions (Services.loopLibrary arena) heap 16 Stored
      (minted body i input pk items outs amount) := by
  have calls := (Services.loop_services (p := permissions) usable 16).guarded.signing Stored
    (minted body i input pk items outs amount)
  have quiet := ((loop_image_root l).steady fun _ h =>
    minted_rooted (outs := outs) (amount := amount) r h).signing.opcodes
  exact {
    user := user
    texts := fun t mem => tap_texts l r (grown_sub t mem)
    byte := tap_constants l r
      (by simp [data, OpCheckSig.tables, HashDriver.constants, GoElement.base, GoElement.image])
    barrier := quiet.barrier
    off := quiet.off
    grows := (Services.grow_services usable).guarded
    clears := Services.clear_services.guarded
    recovers := Services.recover_services.guarded
    slices := calls.slices
    copies := calls.copies }

/-- So the linked code of Write and WriteByte gives the facts that their callers need. -/
theorem writes_run (l : Fits body i input [] pk) (r : Room ledge items) (small : most < 2 ^ 58)
    (deep : 304 ≤ depth) (price : 4 * most + 8199 ≤ fee) :
    WriteRuns permissions (Services.loopLibrary arena) heap depth most fee Stored
      (minted body i input pk items outs amount) :=
  (growth_loaded l r).runs (tap_texts l r (by simp [code, keySpend]))
    (tap_texts l r (by simp [code, keySpend])) deep small fun k le => by
      have := charge_le k
      unfold rounded at le
      omega

end BtcLean.Impl.ISA.X86.Model
