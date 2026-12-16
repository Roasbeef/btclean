import BtcLean.Impl.ISA.X86.EngineWitnessSigningHeld

/-!
  # Transaction records across an ordinary signing allocation

  Checked claims:
  * The signature, sequence and mode passes are preserved by
    every allowed change. The working message and the saved method
    retain their original readbacks.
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

variable {len scripts sequences blanks : Nat}

/-- Every recorded edit remains visible after arbitrary writes in
the three reserved areas, which all end below the copied vectors. -/
theorem SigningHeld.arrays (held : SigningHeld m heap)
    (data : SigningData body i ptr len scripts sequences blanks m) :
    SigningData body i ptr len scripts sequences blanks heap := by
  have gap (x : Word) (k : Nat) (lo : 0x4100000 ≤ x.toNat)
      (hi : x.toNat + k ≤ 0x4a00000) :
      DisjointRead 0x7000 (0x4070000 - 0x7000) x k :=
    separate (by decide) (by omega) (.inl (le_trans (by decide) lo))
  have input := data.inputs.count
  have output := data.outputs.count
  refine ⟨data.inputs.after held.low (gap _ _ (by decide) ?_) (gap _ _ (by decide) ?_),
    data.outputs.after held.low (gap _ _ (by decide) ?_) (gap _ _ (by decide) ?_)⟩
  · change 0x4100000 + _ ≤ _
    omega
  · change 0x4300000 + _ ≤ _
    omega
  · change 0x4200000 + _ ≤ _
    omega
  change 0x4600000 + _ ≤ _
  omega

/-- The eight signing fields and the full method lie in the caller's
protected stack intervals. -/
theorem SigningHeld.read (held : SigningHeld m heap) {x : Word}
    (field : ((signingSP + 72).toNat ≤ x.toNat ∧ x.toNat + n ≤ (signingSP + 136).toNat) ∨
      ((signingSP + 240).toNat ≤ x.toNat ∧ x.toNat + n ≤ singlePtr.toNat)) :
    readLE heap x n = readLE m x n := by
  have lo : (0x7000 : Word).toNat + (shaScratch signingSP + 72) = (signingSP + 72).toNat :=
    by decide
  have hi : (signingSP + 136).toNat + 104 = (signingSP + 240).toNat := by decide
  have endBase : (signingSP + 136).toNat ≤ singlePtr.toNat := by decide
  have start : (signingSP + 72).toNat ≤ (signingSP + 240).toNat := by decide
  exact held x n (separate (by decide) (by omega) (.inl (by omega)))
    (separate (by decide) (by omega) (by omega))
    (separate (by decide) (by omega) (.inr (by omega)))

/-- All fields of the modified working header keep their current values. -/
theorem SigningHeld.header (held : SigningHeld m heap)
    (fields : SigningHeader body i method m (signingSP + 72)) :
    SigningHeader body i method heap (signingSP + 72) := by
  constructor
  all_goals rw [held.read (Or.inl (by decide))]
  exacts [fields.version, fields.inputs, fields.length, fields.capacity,
    fields.outputs, fields.size, fields.room, fields.lock]

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
