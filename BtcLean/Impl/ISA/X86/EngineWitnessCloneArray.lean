import BtcLean.Impl.ISA.X86.EngineWitnessCloneRequest

/-!
  # The x86-64 copy allocator sites

  Checked claims:
  * A bounded request fits the address space, and its grant supplies
    fresh aligned storage outside the caller’s live frame.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead storeLE readLE_store64)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (old live window separate outside interval)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {body : TxBody} {i n : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}
  {m heap scratch first second third fourth : Memory}
  {s t u v a b c d e f g j k x y z : State} {p : Permissions}

/-- The helper creates both pointer tables before copying either record array. -/
inductive CloneArray where
  /-- Each slot will point to its own copied TxIn. -/
  | inPtrs
  /-- Each slot will point to its own copied TxOut. -/
  | outPtrs
  /-- The full input records form one backing array. -/
  | inputs
  /-- The full output records form the final backing array. -/
  | outputs

namespace CloneArray

/-- The measured caller continuations following makeslice. -/
def link : CloneArray → Word
  | .inPtrs => 82
  | .outPtrs => 122
  | .inputs => 266
  | .outputs => 598

/-- The four runtime type pointers selected by those linked calls. -/
def kind : CloneArray → Word
  | .inPtrs => 0x9e8660
  | .outPtrs => 0x9e86c0
  | .inputs => 0xa59f80
  | .outputs => 0xa31220

/-- Storage per element of the requested Go type. -/
def width : CloneArray → Nat
  | .inPtrs | .outPtrs => 8
  | .inputs => 96
  | .outputs => 32

/-- The existing transaction bounds limit each table or backing array. -/
def limit : CloneArray → Nat
  | .inPtrs | .inputs => 2 ^ 15
  | .outPtrs | .outputs => 2 ^ 17

/-- The four separate destinations in allocation order. -/
def base : CloneArray → Word
  | .inPtrs => TxCopy.inputTable
  | .outPtrs => TxCopy.outputTable
  | .inputs => TxCopy.inputRows
  | .outputs => TxCopy.outputRows

/-- Empty slices share a nonnil placeholder and have no readable payload. -/
def address (site : CloneArray) (count : Nat) : Word :=
  if count = 0 then TxCopy.outputRows else site.base

variable {site : CloneArray} {n : Nat} {p : Permissions}

/-- The bounded byte length cannot wrap the 64-bit address space. -/
theorem fits (small : n ≤ site.limit) :
    site.base.toNat + site.width * n ≤ 2 ^ 47 := by
  cases site <;> norm_num [base, width, limit, TxCopy.inputTable, TxCopy.outputTable,
    TxCopy.inputRows, TxCopy.outputRows] at small ⊢ <;> omega

/-- Every byte of a bounded new span is in user address space. -/
theorem user {f : Word → Prop} {a : Word} (bytes : Span f a n)
    (bound : a.toNat + n ≤ 2 ^ 47) : UserSpan f a n := by
  refine ⟨bytes.1, fun j hj => ⟨?_, bytes.2 j hj⟩⟩
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- The actual grant provides aligned, writable storage separate
from the earlier heap and all caller stack words. -/
theorem storage (small : n ≤ site.limit) (space : TxCopy.Allocation p site.base (site.width * n)) :
    Allocated space.grant (bufferKeep cloneSP site.base) cloneSP site.base (site.width * n) := by
  have full := fits small
  have fits := space.read.1
  refine ⟨⟨by cases site <;> decide, user space.read full,
    interval fits (fun _ lo _ held => Nat.not_lt_of_le lo held.1)⟩, user space.write full,
    by cases site <;> decide,
    separate fits (by decide) (.inr (by cases site <;> decide))⟩

end CloneArray

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
