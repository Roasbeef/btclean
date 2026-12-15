import BtcLean.Impl.ISA.RV64.EngineWitnessSigningFrame
import BtcLean.Impl.ISA.Spend.TxCopyOutputs

/-!
  # The two working arrays

  Track each edit cursor independently so that outside writes can
  preserve both arrays without making any claim about script semantics.

  Checked claims:
  * The two stack transfers leave all original rows and both pointer tables intact.
  * Fresh array edits do not alter the eight working fields.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {m heap scratch : Memory} {t c a b u v : State}
  {body : TxBody} {i : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}

variable {n k len out : Nat} {base dst : Word} {z y : State}

/-- The counts indicate how many scripts, sequences, and outputs
have been prepared in the two copied arrays. -/
def SigningData (body : TxBody) (i : Nat) (ptr : Word) (len n k out : Nat)
    (m : Memory) : Prop :=
  TxCopy.InputPass m body i ptr len n k ∧ TxCopy.OutputPass m body out

/-- A store below the allocated tables preserves both edit positions
and every original or changed record field. -/
theorem SigningData.lower {w : Nat} (data : SigningData body i ptr len n k out m)
    (change : Framed m heap dst w) (lo : dst.toNat + w ≤ 0x4070000) :
    SigningData body i ptr len n k out heap := by
  have apart {a : Word} {d : Nat} (hi : a.toNat + d ≤ 2 ^ 64) (start : 0x4070000 ≤ a.toNat) :
      DisjointRead dst w a d := separate (lo.trans (by decide)) hi (.inl (lo.trans start))
  refine ⟨data.1.after change (apart ?_ (by decide)) (apart ?_ (by decide)),
    data.2.after change (apart ?_ (by decide)) (apart ?_ (by decide))⟩
  · exact (Nat.add_le_add_left (Nat.mul_le_mul_left 8 data.1.count) _).trans (by decide)
  · exact (Nat.add_le_add_left (Nat.mul_le_mul_left 96 data.1.count) _).trans (by decide)
  · exact (Nat.add_le_add_left (Nat.mul_le_mul_left 8 data.2.count) _).trans (by decide)
  exact (Nat.add_le_add_left (Nat.mul_le_mul_left 32 data.2.count) _).trans (by decide)

/-- Both arrays begin unedited in the working transaction. -/
theorem CloneCopied.data (copied : CloneCopied body i method ptr code c y z) :
    SigningData body i ptr code.length 0 0 0 (signingWork z.mem z.regs) := by
  have initial : SigningData body i ptr code.length 0 0 0 z.mem :=
    ⟨copied.inputs, TxCopy.OutputPass.start copied.origin.limits.outputs copied.outputs⟩
  exact (initial.lower signingBody_frame (by decide)).lower signingWork_frame (by decide)

/-- A fresh row edit preserves all header words copied by the caller. -/
theorem SigningFields.array (fields : SigningFields body m (signingSP + 72))
    (span : CloneSpan dst n) (change : Framed m heap dst n) :
    SigningFields body heap (signingSP + 72) := by
  have same {x : Word} {k : Nat} (hi : x.toNat + k ≤ 0x4070000) :
      readLE heap x k = readLE m x k := change x k (span.avoid (readable hi))
  obtain ⟨v, a, l, cap, o, len, room, lock⟩ := fields
  constructor <;> simp (disch := decide) only [same] <;> assumption

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
