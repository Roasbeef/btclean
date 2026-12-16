import BtcLean.Impl.ISA.X86.EngineWitnessSigningExec

/-!
  # Disjoint SHA code through every table and row allocation

  Checked claims:
  * All three SHA methods were readable and remain outside every
    writable span, including the new transaction copies.
  * Exactly their bytes gain execute permission.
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

/-- Every byte of the digest routines is readable and protected. -/
def DigestReadOnly (p : Permissions) : Prop :=
  ∀ a, HashText a → p.readable a ∧ ¬p.writable a

/-- The original stack and seven heap windows miss all digest code. -/
theorem hashOriginal : DigestReadOnly permissions := by
  have bound : btcdAMD64ShaResetBase.toNat + btcdAMD64ShaReset.size ≤ 0xa00000 ∧
      btcdAMD64ShaSumBase.toNat + btcdAMD64ShaSum.size ≤ 0xa00000 ∧
      btcdAMD64ShaWriteBase.toNat + btcdAMD64ShaWrite.size ≤ 0xa00000 := by decide +kernel
  have lower : 0x900000 ≤ btcdAMD64ShaResetBase.toNat ∧
      0x900000 ≤ btcdAMD64ShaSumBase.toNat ∧ 0x900000 ≤ btcdAMD64ShaWriteBase.toNat := by
    decide
  intro a text
  simp only [permissions, RV64.EngineWitness.permissions]
  rcases text with pair | pair | pair <;> omega

/-- Each grant excludes every previously readable byte from its
new writable span, in particular all three digest routines. -/
theorem DigestReadOnly.next (earlier : DigestReadOnly p)
    (space : TxCopy.Allocation p ptr n) : DigestReadOnly space.grant := by
  intro a text
  obtain ⟨read, safe⟩ := earlier a text
  refine ⟨space.prior.2.1 _ read, ?_⟩
  rintro (old | ⟨j, hj, rfl⟩)
  · exact safe old
  exact (space.fresh.2 j hj).1 read

/-- The input and output pointer tables and record arrays all
preserve readable, nonwritable digest code. -/
theorem hashAfterCopies (space : TxCopy.Buffers permissions body) :
    DigestReadOnly space.outputs.grant :=
  (((hashOriginal.next space.inputPointers).next space.outputPointers).next
    space.inputs).next space.outputs

/-- The only newly executable bytes are in the three digest routines.
The extension preserves both data permissions exactly. -/
theorem DigestReadOnly.exactAccess (safe : DigestReadOnly p) :
    (∀ a, (hashAccess p).executable a ↔ p.executable a ∨ HashText a) ∧
    (hashAccess p).readable = p.readable ∧ (hashAccess p).writable = p.writable := by
  refine ⟨fun a => ?_, rfl, rfl⟩
  exact or_congr Iff.rfl ⟨And.left, fun text => ⟨text, (safe a text).2⟩⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
