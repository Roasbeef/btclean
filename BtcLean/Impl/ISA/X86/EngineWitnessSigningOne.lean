import BtcLean.Impl.ISA.X86.EngineWitnessSigningHeader

/-!
  # The single-input edit

  Checked claims:
  * The transaction fields outside the input header survive
    both the pointer change and the length and capacity stores.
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

variable {addr cap length size : Word}

/-- Changing just the input slice retains the version, every output
field and the lock time of the same working transaction. -/
theorem SigningBody.one {sp : Word} (fields : SigningBody body m (sp + 72)
    TxCopy.inputTable length length size) :
    SigningBody body (signingOne m sp addr cap) (sp + 72) addr 1 cap size := by
  obtain ⟨v, _, _, _, dst, len, room, lock⟩ := fields
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at dst len room lock
  constructor
  all_goals simp (disch := decide) only [signingOne, BitVec.add_assoc, BitVec.reduceAdd,
    DisjointRead.read_field]
  exacts [v, Scan.read_eight _ _ _, Scan.read_eight _ _ _, Scan.read_eight _ _ _,
    dst, len, room, lock]

/-- The three input-slice stores are confined to the working area. -/
theorem signingOne_kept :
    SigningFrame m (signingOne m signingSP addr cap) :=
  fun _ _ _ gap _ => signingOne_frame _ _ (gap.storeField 8 24 (by decide))

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
