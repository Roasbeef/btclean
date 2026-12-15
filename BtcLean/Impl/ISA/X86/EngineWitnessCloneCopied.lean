import BtcLean.Impl.ISA.X86.EngineWitnessCloneHeld

/-!
  # Both transaction arrays at the signing continuation

  Checked claims:
  * The framed return preserves all earlier table and record
    publications, original scripts, signing fields and header.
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

/-- Both complete pointer tables, all copied records and the active
signing inputs remain live after the helper's return. -/
structure CloneCopied (body : TxBody) (i : Nat) (method : UInt8) (ptr : Word)
    (code : List UInt8) (a b z : State) : Prop where
  /-- All copied input rows retain their original bytes. -/
  inputs : TxCopy.Prefix a.mem (TxFixture.inputPtr i) TxCopy.inputTable TxCopy.inputRows 96
    body.inputs.val.length z.mem
  /-- All copied output rows retain their original bytes. -/
  outputs : TxCopy.Prefix a.mem TxFixture.outputPtr TxCopy.outputTable TxCopy.outputRows 32
    body.outputs.val.length z.mem
  /-- The transaction's script bytes remain unchanged. -/
  original : TxFixture.Kept a.mem z.mem
  /-- Every signing field above the temporary is intact. -/
  slots : CloneSlots ptr code.length i method z.mem
  /-- The code presented for signing retains its original storage. -/
  address : 0x9000 ≤ ptr.toNat ∧ ptr.toNat + code.length ≤ 0x4070000
  /-- The entire chosen program survives the copy. -/
  program : ∀ k (hk : k < code.length), z.mem (ptr + word k) = code[k].toBitVec
  /-- All earlier low memory outside the helper stack is preserved. -/
  kept : CloneFrame b.mem z.mem
  /-- The thread's local segment still belongs to the same caller. -/
  tls : z.fsBase = a.fsBase

/-- Only the 64-byte return area changes after the completed arrays.
The signing caller can therefore still use both tables and the program. -/
theorem CloneReturn.copied (entry : CloneAt body i method ptr code t a)
    (start : CloneRequest body a b)
    (full : CloneOutput body i a b body.outputs.val.length j)
    (tls : y.fsBase = j.fsBase) (mem : y.mem = j.mem)
    (result : CloneReturn body y z)
    (addr : 0x9000 ≤ ptr.toNat ∧ ptr.toNat + code.length ≤ 0x4070000) :
    CloneCopied body i method ptr code a b z := by
  have frame : Framed j.mem z.mem (cloneSP + 72) 64 := mem ▸ result.frame
  have keep := full.kept.trans (CloneFrame.stack (heap := z.mem)
    (fun _ _ gap => frame _ _ (gap.storeField 72 64 (by decide))))
  have safe (x : Word) (n : Nat)
      (lo : 0x4100000 ≤ x.toNat) (hi : x.toNat + n ≤ 0x4a00000) :
      DisjointRead (cloneSP + 72) 64 x n :=
    separate (by decide) (by omega) (.inl (le_trans (by decide) lo))
  have input := entry.tx.limits.inputs
  have output := entry.tx.limits.outputs
  refine ⟨full.inputs.after frame (safe _ _ (by decide) ?_) (safe _ _ (by decide) ?_),
    full.done.after frame (safe _ _ (by decide) ?_) (safe _ _ (by decide) ?_),
    transactionKept (start.kept keep), start.slots entry keep, addr,
    start.program entry keep addr.1 addr.2, keep, ?_⟩
  · change 0x4100000 + _ ≤ _
    omega
  · change 0x4300000 + _ ≤ _
    omega
  · change 0x4200000 + _ ≤ _
    omega
  · change 0x4600000 + _ ≤ _
    omega
  exact result.caller.2.2.2.1.trans (tls.trans full.caller.2.2.2.1)

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
