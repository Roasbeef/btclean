import BtcLean.Impl.ISA.X86.EngineWitnessSigningCursor
import BtcLean.Impl.ISA.X86.ExecuteSigningStep

/-!
  # Reading and editing a copied input

  Checked claims:
  * The grants cover each pointer and its record, both indices are
    exact, and each edit leaves the output rows untouched.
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

/-- A current input slot is readable and the corresponding row is
writable after the four allocator replies. -/
theorem signingAccess (space : TxCopy.Buffers permissions body) (lt : n < body.inputs.val.length) :
    UserSpan space.outputs.grant.readable (TxCopy.inputTable + word (8 * n)) 8 ∧
    UserSpan space.outputs.grant.writable (TxCopy.row n) 96 := by
  obtain ⟨_, slot⟩ := CloneInput.fresh (lt.trans_le space.bounds.inputs)
  refine ⟨CloneArray.user ?_ slot.2, ((CloneInput.access space lt).2.mono
    (fun x h => ⟨h.1, space.outputs.prior.2.2 x h.2⟩))⟩
  exact (space.inputPointers.read.field _ _ (by omega)).mono (fun x h =>
    space.outputs.prior.2.1 x (space.inputs.prior.2.1 x (space.outputPointers.prior.2.1 x h)))

/-- Equality of two measured indices is exactly equality of their register values. -/
theorem signingIndex (small : n < 2 ^ 15) (selected : i < 2 ^ 15) :
    word n = word i ↔ n = i := by
  refine ⟨fun eq => ?_, congrArg word⟩
  have same := congrArg BitVec.toNat eq
  simp only [word, BitVec.toNat_ofNat] at same
  omega

/-- The write barrier remains inactive outside both signing headers. -/
theorem SigningFrame.disabled (entry : CloneAt body i method ptr code t a)
    (start : CloneRequest body a b) (copied : CloneCopied body i method ptr code a b z)
    (frame : SigningFrame z.mem heap) : readLE heap btcdAMD64Barrier 4 = 0 :=
  (frame.read (by decide) (separate (by decide) (by decide) (by decide))
    (separate (by decide) (by decide) (by decide))).trans (start.disabled entry copied.kept)

/-- Changing any part of one copied input record preserves the complete
table and record view of the outputs. -/
theorem outputsAfterInput {k : Nat} (pass : TxCopy.OutputPass m body k)
    (small : n < 2 ^ 15) (frame : Framed m heap (TxCopy.row n) 96) :
    TxCopy.OutputPass heap body k := by
  have addr : (TxCopy.row n).toNat = 0x4300000 + 96 * n := by
    rw [TxCopy.row, BitVec.toNat_add, word, BitVec.toNat_ofNat]
    change (0x4300000 + _ % _) % _ = _
    omega
  have limit := pass.count
  apply pass.after frame
  · apply RV64.EngineWitness.separate
    · omega
    · change 0x4200000 + _ ≤ _
      omega
    right
    change 0x4200000 + _ ≤ _
    omega
  apply RV64.EngineWitness.separate
  · omega
  · change 0x4600000 + _ ≤ _
    omega
  left
  change _ ≤ 0x4600000
  omega

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
