import BtcLean.Impl.ISA.Core.LegacyField
import BtcLean.Impl.ISA.Spend.TxLimits

/-!
  # The common input for both Core signature checkers

  The loader supplies the virtual table pointer at 0x4800. Caller
  data start eight bytes later. The checker stores the spent coin
  amount and input number. A null cache is a concrete legacy call.

  Checked claims:
  * Every selected input in bounds fits the four-byte checker field.
  * Installed fields suffice to recover the transaction, selected input,
    amount and cache pointer on both architectures.
-/

namespace BtcLean.Impl.ISA.Core.Legacy

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Tokenizer (word)

open BtcLean.Impl.ISA.RV64.EngineWitness (Segment)

/-- The pointer to the checker passed into VerifyScript on both targets. -/
def checker : Word := 0x4800

/-- The transaction header precedes the record arrays and script pools. -/
def transaction : Word := 0x2400000

/-- Every listed byte has its original value at the linked address. -/
def Installed (m : Memory) (ls : List Segment) : Prop :=
  ∀ seg ∈ ls, ∀ j, j < seg.size → m (seg.start + word j) = seg.byte j

variable {m : Memory} {ls : List Segment} {p v : Word} {i : Nat} {coin : Coin}

/-- Ordered segments install every byte without overlap. -/
theorem installed (ok : Segment.ordered 0 ls = true) : Installed (Segment.load ls) ls :=
  fun _ member => Segment.installed ok member

/-- A listed eight-byte field has its supplied value in the assembled memory. -/
theorem Installed.wordAt (h : Installed m ls) (mem : Segment.field p v ∈ ls) :
    readLE m p 8 = v :=
  Field.read8 (h _ mem)

/-- A listed four-byte field retains its low 32 bits in the assembled memory. -/
theorem Installed.fourAt (h : Installed m ls) (mem : field32 p v ∈ ls) :
    readLE m p 4 = (v.truncate 32).zeroExtend 64 :=
  Field.read4 (h _ mem)

/-- The four checker arguments occupy separate fields after the loader's pointer. -/
def arguments (i : Nat) (coin : Coin) : List Segment :=
  [.field (checker + 8) transaction, field32 (checker + 20) (word i),
   .field (checker + 24) coin.output.value.toBitVec, .field (checker + 32) 0]

/-- The selected input index fits in a four-byte field without truncation. -/
theorem indexFits {body : TxBody} {input : TxIn} (limits : Spend.TxLimits body)
    (selected : body.inputs.val[i]? = some input) : i < 2 ^ 32 := by
  have valid : i < body.inputs.val.length := (List.getElem?_eq_some_iff.mp selected).choose
  have bound := limits.inputs
  omega

/-- Both checker methods receive the same index, spent amount and
transaction address from the installed bytes, with a null cache. -/
theorem checkerFields (h : Installed m (arguments i coin)) (valid : i < 2 ^ 32) :
    CheckerFields m checker transaction i coin.output.value.toBitVec := by
  refine ⟨h.wordAt (by simp [arguments]), ?_, h.wordAt (by simp [arguments]),
    h.wordAt (by simp [arguments])⟩
  exact Field.readNat (h (field32 (checker + 20) (word i)) (by simp [arguments])) valid

end BtcLean.Impl.ISA.Core.Legacy
