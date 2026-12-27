import BtcLean.Impl.ISA.X86.HashBRun
import BtcLean.Impl.ISA.X86.ModelTaprootSupplies

/-!
  # The linked HashB in one example memory on x86-64

  HashB needs its own code, the descriptor of its array, the allocator and
  sha256.Sum256. The memory and the library of the example meet these premises.

  Checked claims:
  * In the example, every run of the linked code of HashB does what the option
    of the annex needs.
-/

namespace BtcLean.Impl.ISA.X86.Model

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.WitnessFixture (Room)

set_option maxRecDepth 65536

variable {body : TxBody} {i : Nat} {input : TxIn} {pk : List UInt8} {items : List (List UInt8)}
  {outs : List TxOut} {amount : Word} {most depth fee : Nat}

/-- The example memory holds the linked HashB, and its library serves the calls. -/
theorem digest_loaded (l : Fits body i input [] pk) (r : Room ledge items) (large : 32 ≤ most) :
    HashB.Needs permissions (Services.loopLibrary arena) heap 16 most Stored
      (minted body i input pk items outs amount) := by
  have runtime := (Services.loop_services (p := permissions) usable 16).guarded
  exact {
    user := user
    code := by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
      refine ⟨?_, ?_, ?_⟩ <;> apply tap_texts l r <;>
        simp [code, keySpend, OpCheckSig.texts, HashDriver.texts, Wire.texts]
    sha := runtime.sums.deeper le_rfl large
    make := runtime.hashes.create
    type := tap_constants l r (by simp [data, constants]) }

/-- So the linked code gives the facts that the option of the annex needs. -/
theorem digest_run (l : Fits body i input [] pk) (r : Room ledge items) (small : most < 2 ^ 61)
    (deep : 96 ≤ depth) (price : 32 ≤ fee) :
    HashBRuns permissions (Services.loopLibrary arena) heap depth most fee Stored
      (minted body i input pk items outs amount) :=
  (digest_loaded l r le_rfl).runs deep price small

end BtcLean.Impl.ISA.X86.Model
