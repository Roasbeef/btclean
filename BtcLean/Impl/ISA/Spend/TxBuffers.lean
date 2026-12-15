import BtcLean.Impl.ISA.Spend.TxAllocation
import BtcLean.Impl.ISA.Spend.TxLimits

/-!
  # Four successive transaction copy requests

  Both callers use the same 64-bit Go record layout. The two pointer
  tables precede storage for the copied input and output records.
  Only the requested number of bytes becomes accessible at each step.

  Checked claims:
  * The stripped transaction bounds suffice for all four requests.
  * The new spans are fresh with respect to all earlier access.
-/

namespace BtcLean.Impl.ISA.Spend.TxCopy

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.RV64

/-- The first fresh allocation holds the input pointer table. -/
def inputTable : Word := 0x4100000

/-- The second allocation holds the output pointer table. -/
def outputTable : Word := 0x4200000

/-- The third allocation holds the contiguous copied inputs. -/
def inputRows : Word := 0x4300000

/-- The fourth allocation holds the contiguous copied outputs. -/
def outputRows : Word := 0x4600000

/-- The caller precedes the allocation area and the transaction meets
the existing bounds on the number of records and combined scripts. -/
structure Buffers (p : Permissions) (body : TxBody) : Prop where
  /-- All current access is below the first new range. -/
  old : Below p inputTable.toNat
  /-- The same transaction fits the original stripped fixture. -/
  bounds : TxLimits body

namespace Buffers

variable {p : Permissions} {body : TxBody}

private theorem later {q : Permissions} {a b : Nat} (old : Below q a)
    (le : a ≤ b) : Below q b := fun x hx => (old x hx).trans_le le

/-- Each input contributes eight fresh bytes in the first table. -/
theorem inputPointers (space : Buffers p body) :
    Allocation p inputTable (8 * body.inputs.val.length) := by
  apply Allocation.above space.old le_rfl
  change 0x4100000 + _ ≤ _
  have n := space.bounds.inputs
  omega

/-- The second table covers all output slots and misses the first table. -/
theorem outputPointers (space : Buffers p body) :
    Allocation space.inputPointers.grant outputTable (8 * body.outputs.val.length) := by
  have n := space.bounds.inputs
  have k := space.bounds.outputs
  apply Allocation.above (space.inputPointers.below (later space.old
    (show inputTable.toNat ≤ outputTable.toNat by decide)) ?_) le_rfl
  · change 0x4200000 + _ ≤ _
    omega
  change 0x4100000 + _ ≤ 0x4200000
  omega

/-- Every 96-byte input record fits above the two pointer tables. -/
theorem inputs (space : Buffers p body) :
    Allocation space.outputPointers.grant inputRows (96 * body.inputs.val.length) := by
  have n := space.bounds.inputs
  have k := space.bounds.outputs
  have bound : Below p inputRows.toNat := later space.old (by decide)
  apply Allocation.above (space.outputPointers.below (space.inputPointers.below bound
    (by change 0x4100000 + _ ≤ 0x4300000; omega))
    (by change 0x4200000 + _ ≤ 0x4300000; omega)) le_rfl
  change 0x4300000 + _ ≤ _
  omega

/-- The output records occupy only their requested bytes above the inputs. -/
theorem outputs (space : Buffers p body) :
    Allocation space.inputs.grant outputRows (32 * body.outputs.val.length) := by
  have n := space.bounds.inputs
  have k := space.bounds.outputs
  have bound : Below p outputRows.toNat := later space.old (by decide)
  apply Allocation.above (space.inputs.below (space.outputPointers.below
    (space.inputPointers.below bound (by change 0x4100000 + _ ≤ 0x4600000; omega))
    (by change 0x4200000 + _ ≤ 0x4600000; omega))
    (by change 0x4300000 + _ ≤ 0x4600000; omega)) le_rfl
  change 0x4600000 + _ ≤ _
  omega

end Buffers

end BtcLean.Impl.ISA.Spend.TxCopy
