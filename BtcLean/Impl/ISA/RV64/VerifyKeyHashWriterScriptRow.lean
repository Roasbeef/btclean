import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterScriptPayload

/-!
  # The selected row of the RV64 signing vector

  The selected row uses the processed script. The two scans
  determine the count and the exact payload before control
  rejoins the same sequence writer as on unselected rows.

  Checked claims:
  * The script count and payload fit the receiver counter.
  * All selected writes and both scans admit a joint execution.
  * The receiver advances by exactly the modified record.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access readable writable executable imageIndex)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)
open Core.Legacy (transaction HeaderAt caller)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {s t u v w : State}
variable {body : TxBody} {i j : Nat} {bytes locking hash signature : List UInt8}
  {entry : State}

open Core.Legacy (inputPrefix)
open BtcLean.Serialize
variable {tx : Tx} {coin : Coin} {input : TxIn}

open BtcLean.Impl.ISA.TokenizerImages
variable {code : List UInt8} {pos n : Nat} {second : Bool}
  {base ptr address array : Word} {key : List UInt8} {method : UInt8}


variable {P Q : State → Prop} {x : TxIn}

/-- The two passes, length, payload and sequence share the same
successive caller states and SHA receiver. -/
def ScriptThrough (bytes code : List UInt8) (x : TxIn) (s : State) (next : State → Prop) : Prop :=
  let counted := bytes ++ CompactSize.encode (UInt64.ofNat code.length)
  ScannedThrough bytes code s fun scanned =>
    PayloadThrough counted code scanned fun after =>
      SequenceThrough (counted ++ code) x after next

/-- Every continuation starts at the final sequence return. -/
theorem ScriptThrough.extend (h : ScriptThrough bytes code x s P)
    (step : ∀ {out}, P out → Q out) : ScriptThrough bytes code x s Q :=
  ScannedThrough.extend h fun payload =>
    payload.extend fun copy => copy.extend step

/-- One sequence of admitted responses completes the selected record. -/
theorem ScriptThrough.witness (h : ScriptThrough bytes code x s P) : ∃ out, P out := by
  obtain ⟨_, payload⟩ := ScannedThrough.witness h
  obtain ⟨_, copy⟩ := payload.witness
  exact copy.witness

/-- The selected input appends the count and bytes of the actual
processed script before the unchanged original sequence. -/
theorem inputBytes_selected (selected : body.inputs.val[i]? = some input)
    (size : hash.length = 20) :
    let code := Spend.keyHashCode hash signature
    inputBytes body i (i + 1) hash signature size =
      pointBytes (inputBytes body i i hash signature size) input ++
        CompactSize.encode (UInt64.ofNat code.length) ++ code ++ Codec.encode input.sequence := by
  intro code
  obtain ⟨valid, eq⟩ := List.getElem?_eq_some_iff.mp selected
  rw [inputBytes, Core.Legacy.recordPoint_step valid _ valid]
  simp only [beq_self_eq_true, ↓reduceIte, eq]
  rfl

/-- The selected row writes one count and one contiguous payload
and resumes after the exact original sequence. -/
theorem InputCursor.script (size : hash.length = 20)
    (h : InputCursor entry tx.body i i
      (pointBytes (inputBytes tx.body i i hash signature size) input) s)
    (source : ScriptSource (supplied := caller tx i coin) locking
      (Spend.keyHashCode hash signature) base entry)
    (limits : Spend.TxLimits tx.body) (selected : tx.body.inputs.val[i]? = some input)
    (pc : s.pc = coreRV64SignatureHashBase + 588) :
    ScriptThrough (pointBytes (inputBytes tx.body i i hash signature size) input)
      (Spend.keyHashCode hash signature) input s
      (AtRow entry tx.body i (i + 1) (inputBytes tx.body i (i + 1) hash signature size)) := by
  let supplied := caller tx i coin
  obtain ⟨valid, eq⟩ := List.getElem?_eq_some_iff.mp selected
  have fits := inputBytes_fit (i := i) (j := i) (signature := signature) limits size
  have bound : (Spend.keyHashCode hash signature).length ≤ 25 := by
    rw [Spend.keyHashCode_length size]
    split <;> omega
  have room : (CompactSize.encode (UInt64.ofNat
      (Spend.keyHashCode hash signature).length)).length = 1 := by
    rw [Spend.keyHashCode_length size]
    split <;> rfl
  apply (h.scan source pc (by rw [pointBytes_length]; omega)).extend
  intro scanned done
  apply (done.write source (by rw [List.length_append, pointBytes_length]; omega)).extend
  intro after copy
  have result := copy.write source.image source.size limits selected valid (by
    rw [List.length_append, List.length_append, pointBytes_length]
    omega)
  dsimp only at result
  rw [eq] at result
  rw [inputBytes_selected selected size]
  exact result

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter
