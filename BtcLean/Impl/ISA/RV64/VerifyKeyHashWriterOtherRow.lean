import BtcLean.Impl.ISA.RV64.VerifyKeyHashWriterSequencePath

/-!
  # An unselected input in the RV64 signing loop

  The same cursor survives the two outpoint writes, the count
  helper and the sequence copy. An original scriptSig of any size
  contributes only the empty script length on this branch.

  Checked claims:
  * A nonselected row emits its outpoint, zero and its sequence.
  * Each completion advances the independent modified prefix.
  * All four measured calls admit a joint execution.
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
variable {body : TxBody} {i j : Nat} {bytes hash signature : List UInt8}
  {entry : State}

open Core.Legacy (inputPrefix)
open BtcLean.Serialize
variable {tx : Tx} {coin : Coin} {input : TxIn}


variable {P Q : State → Prop} {x : TxIn}

/-- Follow the original outpoint, the count for an empty script and
the original sequence in a single continuation. -/
def OtherThrough (bytes : List UInt8) (x : TxIn) (s : State) (next : State → Prop) : Prop :=
  let point := pointBytes bytes x
  PointThrough bytes x s fun atTest =>
    SkipThrough point atTest fun atCopy =>
      SequenceThrough (point ++ CompactSize.encode 0) x atCopy next

/-- An extension starts at the actual next row on every path. -/
theorem OtherThrough.extend (h : OtherThrough bytes x s P)
    (step : ∀ {out}, P out → Q out) : OtherThrough bytes x s Q :=
  PointThrough.extend h fun skip =>
    skip.extend fun copy => copy.extend step

/-- The outpoint, empty script and sequence can all return in order. -/
theorem OtherThrough.witness (h : OtherThrough bytes x s P) : ∃ out, P out := by
  obtain ⟨_, _, _, _, _, second⟩ := WriteThrough.witness h
  obtain ⟨_, _, _, _, _, count⟩ := second.witness
  obtain ⟨_, copy⟩ := count.witness
  exact copy.witness

/-- An unselected record adds exactly the previous outpoint, zero
length and four sequence bytes to the independent signing prefix. -/
theorem inputBytes_other (valid : i < body.inputs.val.length)
    (size : hash.length = 20) (active : j < body.inputs.val.length) (other : j ≠ i) :
    let x := body.inputs.val[j]
    inputBytes body i (j + 1) hash signature size =
      pointBytes (inputBytes body i j hash signature size) x ++ CompactSize.encode 0 ++
        Codec.encode x.sequence := by
  intro x
  simp only [inputBytes, Core.Legacy.recordPoint_step valid _ active, pointBytes,
    beq_eq_false_iff_ne.mpr other, Bool.false_eq_true, ↓reduceIte, List.append_nil]
  rfl

/-- From any active nonselected row the loop reaches the following
position with the exact extended signing prefix. -/
theorem AtRow.other (size : hash.length = 20)
    (h : AtRow entry tx.body i j (inputBytes tx.body i j hash signature size) s)
    (image : ImageAt (supplied := caller tx i coin) hash entry.mem)
    (guard : readLE entry.mem 0x6028 8 = 0xc0ffee) (limits : Spend.TxLimits tx.body)
    (selected : tx.body.inputs.val[i]? = some input) (active : j < tx.body.inputs.val.length)
    (other : j ≠ i) :
    OtherThrough (inputBytes tx.body i j hash signature size) tx.body.inputs.val[j] s
      (AtRow entry tx.body i (j + 1) (inputBytes tx.body i (j + 1) hash signature size)) := by
  let supplied := caller tx i coin
  have valid := (List.getElem?_eq_some_iff.mp selected).choose
  have fits := inputBytes_fit (i := i) (j := j) (signature := signature) limits size
  have chosen := lt_of_lt_of_le valid limits.inputs
  have walk := lt_of_lt_of_le active limits.inputs
  obtain ⟨pc, cursor⟩ := h
  rw [ite_eq_left active] at pc
  apply (cursor.writePoint size image limits selected active pc).extend
  rintro atTest ⟨back, live⟩
  apply (live.skip image guard size chosen walk other back (by
    rw [pointBytes_length]
    omega)).extend
  intro atCopy copy
  rw [inputBytes_other valid size active other]
  exact copy.write image size limits selected active (by
    rw [List.length_append, pointBytes_length, show (CompactSize.encode 0).length = 1 by rfl]
    omega)

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash.LegacyWriter
