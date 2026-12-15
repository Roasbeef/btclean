import BtcLean.Impl.ISA.RV64.EngineWitnessCloneReserve

/-!
  # The four copy buffers on RV64 btcd

  Each kind identifies one caller link, one exact type argument, a
  fixed stride and the count limit on the corresponding source list.

  Checked claims:
  * All data requests fit within their designated areas.
  * The returned storage is disjoint from caller-live data.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {i pos : Nat} {sig h bytes code : List UInt8} {signature key : Script.Token}
  {body : TxBody} {input : TxIn} {method : UInt8} {m heap : Memory}
  {j s t u v a b c : State} {ptr : Word}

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
  | .inPtrs => 90
  | .outPtrs => 114
  | .inputs => 202
  | .outputs => 476

/-- The four runtime type pointers selected by those linked calls. -/
def kind : CloneArray → Word
  | .inPtrs => 0x4c1240
  | .outPtrs => 0x4c12a0
  | .inputs => 0x532940
  | .outputs => 0x509b40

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
    site.base.toNat + site.width * n ≤ 2 ^ 64 := by
  cases site <;> norm_num [base, width, limit, TxCopy.inputTable, TxCopy.outputTable,
    TxCopy.inputRows, TxCopy.outputRows] at small ⊢ <;> omega

/-- The actual grant provides aligned, writable storage separate
from the earlier heap and all caller stack words. -/
theorem storage (space : TxCopy.Allocation p site.base (site.width * n)) :
    Allocated space.grant (bufferLive cloneSP site.base) cloneSP site.base (site.width * n) := by
  have fits := space.read.1
  refine ⟨⟨by cases site <;> decide, space.read,
    interval fits (fun _ lo _ held => Nat.not_lt_of_le lo held.1)⟩, space.write,
    by cases site <;> decide,
    separate fits (by decide) (.inr (by cases site <;> decide))⟩

end CloneArray

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
