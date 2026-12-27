import BtcLean.Impl.ISA.X86.BufferLinked
import BtcLean.Impl.ISA.X86.ModelBuffer
import BtcLean.Impl.ISA.X86.OpCheckSigLinked
import BtcLean.Impl.ISA.X86.WireLinked

/-!
  # The linked writers in one example memory on x86-64

  The writers for a buffer need their own code, the pool of buffers, the
  allocator and the methods of the buffer. The memory and the library of the
  example meet these premises, and the methods are linked code too.

  Checked claims:
  * In the example, every run of the linked code of the four writers does what the
    Taproot code needs. The same holds for the two writers with a digest and for
    binary.Write with an int64.
-/

namespace BtcLean.Impl.ISA.X86.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.WitnessFixture (Room)

set_option maxRecDepth 65536

variable {body : TxBody} {i : Nat} {input : TxIn} {pk : List UInt8} {items : List (List UInt8)}
  {outs : List TxOut} {amount : Word} {most depth fee : Nat}

/-- The example memory holds the linked writers and the linked methods of the buffer, and its
library serves the other calls. -/
theorem writers_loaded (l : Fits body i input [] pk) (r : Room ledge items)
    (small : most < 2 ^ 58) :
    Wire.BufferLoans permissions (Services.loopLibrary arena) heap 304 most (4 * most + 8199)
      Stored (minted body i input pk items outs amount) := by
  have calls := (Services.loop_services (p := permissions) usable 304).guarded.signing Stored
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
    signed := ⟨image.tags (btcdAMD64PutUint32Base, btcdAMD64PutUint32) (by simp [Wire.tagTexts]),
      tap_constants l r (by simp [data, keyConstants, Wire.Integer.type]),
      tap_constants l r (by simp [data, integers, Wire.Integer.size]),
      tap_constants l r (by simp [data, integers, Wire.Integer.fast])⟩
    method := tap_texts l r (by simp [code, keySpend])
    table := tap_constants l r (by simp [data, keyConstants])
    calls := writes_run l r small le_rfl le_rfl }

/-- So the linked code gives the facts that the Taproot code needs. -/
theorem writers_run (l : Fits body i input [] pk) (r : Room ledge items) (small : most < 2 ^ 58) :
    BufferRuns permissions (Services.loopLibrary arena) heap 680 most (fare most) Stored
      (minted body i input pk items outs amount) :=
  (writers_loaded l r small).runs le_rfl (by decide) (by
    change 8 * ((8 + 7) / 8) + _ ≤ 16 * most + 32804
    omega) (by
    change 8 * ((4 + 7) / 8) + _ ≤ 16 * most + 32804
    omega) (by omega)

/-- The linked code of the two writers for a digest gives the facts that the Taproot code needs. -/
theorem wires_run (l : Fits body i input [] pk) (r : Room ledge items) (deep : 392 ≤ depth)
    (price : 8 ≤ fee) :
    WireRuns permissions (Services.loopLibrary arena) heap depth fee Stored
      (minted body i input pk items outs amount) :=
  have calls := (Services.loop_services (p := permissions) usable 16).guarded.signing Stored
    (minted body i input pk items outs amount)
  have image := ((loop_image_root l).steady fun _ h =>
    minted_rooted (outs := outs) (amount := amount) r h).signing
  Wire.Writers.runs ⟨(calls.hash image.toImage).lends, by
    simp only [Wire.writerTexts, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
      implies_true, and_true]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> apply tap_texts l r <;> simp [code, native, deferred]⟩ deep price

/-- The linked binary.Write also writes an int64 to a buffer. -/
theorem amounts_run (l : Fits body i input [] pk) (r : Room ledge items) (small : most < 2 ^ 58) :
    AmountRuns permissions (Services.loopLibrary arena) heap 520 most (4 * most + 8207) Stored
      (minted body i input pk items outs amount) :=
  (writers_loaded l r small).amounts
    ⟨tap_texts l r (by simp [code, growing, Wire.Integer.put]),
      tap_constants l r (by simp [data, integers, Wire.Integer.type]),
      tap_constants l r (by simp [data, integers, Wire.Integer.size]),
      tap_constants l r (by simp [data, integers, Wire.Integer.fast])⟩ (by decide) (by
    change 8 * ((8 + 7) / 8) + _ ≤ _
    omega)

end BtcLean.Impl.ISA.X86.Model
