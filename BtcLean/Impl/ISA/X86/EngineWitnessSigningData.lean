import BtcLean.Impl.ISA.X86.EngineWitnessSigningPrepare
import BtcLean.Impl.ISA.Spend.TxCopyEdit
import BtcLean.Impl.ISA.Spend.TxCopyOutputSigning

/-!
  # Retaining the copied vectors during setup

  Checked claims:
  * All four allocations and the unedited rows survive the two
    writes to disjoint headers in the signing frame.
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

/-- The two arrays retain their current edit counts while the caller
prepares the working message or changes its vector headers. -/
structure SigningData (body : TxBody) (i : Nat) (ptr : Word) (len scripts sequences blanks : Nat)
    (m : Memory) : Prop where
  /-- The copied input records have the indicated scripts and sequences. -/
  inputs : TxCopy.InputPass m body i ptr len scripts sequences
  /-- The copied outputs have exactly the specified blank prefix. -/
  outputs : TxCopy.OutputPass m body blanks

variable {len scripts sequences blanks : Nat}

/-- A write confined to the original signing stack preserves both
pointer arrays and both record arrays. -/
theorem SigningData.stack {dest : Word} (state : SigningData body i ptr len
    scripts sequences blanks m) (frame : Framed m heap dest n)
    (lo : dest.toNat + n ≤ 0x9000) :
    SigningData body i ptr len scripts sequences blanks heap := by
  have safe (x : Word) (w : Nat) (start : 0x4100000 ≤ x.toNat)
      (fits : x.toNat + w ≤ 0x4a00000) : DisjointRead dest n x w :=
    separate (by omega) (by omega) (.inl (by omega))
  have input := state.inputs.count
  have output := state.outputs.count
  refine ⟨state.inputs.after frame (safe _ _ (by decide) ?_) (safe _ _ (by decide) ?_),
    state.outputs.after frame (safe _ _ (by decide) ?_) (safe _ _ (by decide) ?_)⟩
  · change 0x4100000 + _ ≤ _
    omega
  · change 0x4300000 + _ ≤ _
    omega
  · change 0x4200000 + _ ≤ _
    omega
  change 0x4600000 + _ ≤ _
  omega

/-- The exact copy return supplies both untouched vectors, and
both header writes preserve the contents of every row. -/
theorem CloneCopied.working (entry : CloneAt body i method ptr code t a)
    (copied : CloneCopied body i method ptr code a b z) :
    SigningData body i ptr code.length 0 0 0 (signingWorking z) := by
  have data : SigningData body i ptr code.length 0 0 0 z.mem :=
    ⟨copied.inputs.beginInputs entry.tx _ _,
      TxCopy.OutputPass.start entry.tx.limits.outputs
        (fun _ lt => copied.outputs.output entry.tx lt lt)⟩
  exact (data.stack (signingLocal_frame z) (by decide)).stack
    (signingWorking_frame z) (by decide)

/-- A write outside the current working header preserves its fields. -/
theorem SigningBody.after {base addr inp count cap size : Word}
    (fields : SigningBody body m base inp count cap size)
    (frame : Framed m heap addr n) (safe : DisjointRead addr n base 64) :
    SigningBody body heap base inp count cap size := by
  have first := frame _ _ (safe.field 0 4 (by decide))
  rw [BitVec.add_zero] at first
  constructor
  · rw [first, fields.version]
  · exact (frame _ _ (safe.field 8 8 (by decide))).trans fields.inputs
  · exact (frame _ _ (safe.field 16 8 (by decide))).trans fields.length
  · exact (frame _ _ (safe.field 24 8 (by decide))).trans fields.capacity
  · exact (frame _ _ (safe.field 32 8 (by decide))).trans fields.outputs
  · exact (frame _ _ (safe.field 40 8 (by decide))).trans fields.size
  · exact (frame _ _ (safe.field 48 8 (by decide))).trans fields.room
  exact (congrArg (BitVec.truncate 32) (frame _ _ (safe.field 56 4 (by decide)))).trans fields.lock

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
