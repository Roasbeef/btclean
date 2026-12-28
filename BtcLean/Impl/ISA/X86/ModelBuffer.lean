import BtcLean.Impl.ISA.X86.GrowLibrary
import BtcLean.Impl.ISA.X86.ModelTaprootSupplies
import BtcLean.Impl.ISA.X86.WriteLinked

/-!
  # The linked methods of a bytes.Buffer in one example memory on x86-64

  Write and WriteByte need their own code, the code that grows a buffer and the
  runtime. The memory and the library of the example meet these premises. The proof
  uses only the bytes of the linked program, so it holds for every spend.

  Checked claims:
  * In the example, every run of the linked code of Write and WriteByte does what
    the writers and the Taproot code need.
-/

namespace BtcLean.Impl.ISA.X86.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages

set_option maxRecDepth 65536

variable {body : TxBody} {i : Nat} {input : TxIn} {sig pk : List UInt8} {most depth fee : Nat}

private theorem grown_sub : ∀ t ∈ BufferGrow.texts, t ∈ code := by
  unfold BufferGrow.texts
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [code, growing, hashing, OpCheckSig.texts, HashDriver.texts, Wire.lendTexts]

/-- The example memory holds the code that grows a buffer, and its library serves the calls. -/
theorem growth_loaded (l : Fits body i input sig pk) :
    BufferGrow.Needs permissions linkedLibrary heap 16 Rooted
      (start body i input sig pk) := by
  have calls := (Services.loop_services (p := permissions) usable 16).guarded.signing Rooted
    (start body i input sig pk)
  have quiet := (loop_image_root l).signing.opcodes
  exact {
    user := user
    texts := fun t mem => linked_root l (grown_sub t mem)
    byte := constant_root l
      (by simp [data, OpCheckSig.tables, HashDriver.constants, GoElement.base, GoElement.image])
    barrier := quiet.barrier
    off := quiet.off
    grows := (Services.grow_services usable).guarded.joined walled user
    clears := Services.clear_services.guarded.joined
    recovers := Services.recover_services.guarded.joined walled user
    slices := calls.slices.joined walled user
    copies := calls.copies.joined }

/-- So the linked code of Write and WriteByte gives the facts that their callers need. -/
theorem writes_run (l : Fits body i input sig pk) (small : most < 2 ^ 58) (deep : 304 ≤ depth)
    (price : 2 * most + 8199 ≤ fee) :
    WriteRuns permissions linkedLibrary heap depth most fee Rooted
      (start body i input sig pk) :=
  (growth_loaded l).runs (linked_root l (by simp [code, keySpend]))
    (linked_root l (by simp [code, keySpend])) deep small fun k le => by
      have := charge_le k
      unfold rounded at le
      omega

end BtcLean.Impl.ISA.X86.Model
