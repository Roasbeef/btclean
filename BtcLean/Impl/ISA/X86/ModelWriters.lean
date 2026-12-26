import BtcLean.Impl.ISA.X86.BufferLinked
import BtcLean.Impl.ISA.X86.ModelTaprootSupplies

/-!
  # The linked writers in one example memory on x86-64

  The writers for a buffer need their own code, the pool of buffers and the
  allocator. The memory and the library of the example meet these premises.

  Checked claims:
  * In the example, every run of the linked code of the four writers does what the
    Taproot code needs.
-/

namespace BtcLean.Impl.ISA.X86.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.WitnessFixture (Room)

set_option maxRecDepth 65536

variable {body : TxBody} {i : Nat} {input : TxIn} {pk : List UInt8} {items : List (List UInt8)}
  {outs : List TxOut} {amount : Word} {most : Nat}

/-- The example memory holds the linked writers, and its library serves their calls. -/
theorem writers_loaded (l : Fits body i input [] pk) (r : Room ledge items) (small : most < 2 ^ 62)
    (large : 32 ≤ most) (price : arena.heap.charge most ≤ most) :
    Wire.BufferLoans permissions (Services.loopLibrary arena) heap costs.stack most most Stored
      (minted body i input pk items outs amount) := by
  have calls := (Services.loop_services (p := permissions) usable 16).guarded.signing Stored
    (minted body i input pk items outs amount)
  have image := ((loop_image_root l).steady fun _ h =>
    minted_rooted (outs := outs) (amount := amount) r h).signing
  exact {
    codes := ⟨user, fun t mem => image.writers t (List.mem_of_mem_tail mem)⟩
    outer := image.lenders
    pool := calls.pool
    slices := calls.slices
    byte := tap_constants l r (by simp [data, constants, OpCheckSig.tables, HashDriver.constants])
    cell := image.cell
    writers := by
      simp only [Wire.writerTexts, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
        implies_true, and_true]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> apply tap_texts l r <;> simp [code, native, deferred]
    point := tap_texts l r (by simp [code, keySpend])
    last := tap_texts l r (by simp [code, deferred])
    tags := ⟨user, image.tags, image.orders⟩
    signed := ⟨tap_constants l r (by simp [data, keyConstants, Wire.Integer.type]),
      tap_constants l r (by simp [data, integers, Wire.Integer.size]),
      tap_constants l r (by simp [data, integers, Wire.Integer.fast])⟩
    method := tap_texts l r (by simp [code, keySpend])
    table := tap_constants l r (by simp [data, keyConstants])
    calls := (Services.buffer_services (depth := costs.stack) (most := most) usable
      small price large).guarded.toBufferWrites }

/-- So the linked code gives the facts that the Taproot code needs. -/
theorem writers_run (l : Fits body i input [] pk) (r : Room ledge items) (small : most < 2 ^ 62)
    (large : 32 ≤ most) (price : arena.heap.charge most ≤ most) :
    BufferRuns permissions (Services.loopLibrary arena) heap 432 most (8 + 4 * most) Stored
      (minted body i input pk items outs amount) :=
  (writers_loaded l r small large price).runs (by decide) le_rfl le_rfl (by
    change 8 * ((4 + 7) / 8) + _ ≤ _
    omega) (by omega)

end BtcLean.Impl.ISA.X86.Model
