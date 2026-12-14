import BtcLean.Impl.ISA.Spend.SplitFixture
import BtcLean.Transaction.TxIn
import BtcLean.Transaction.TxOut

/-!
  # Legacy transaction records for the two btcd callers

  Both 64-bit Go layouts place a slice header at offset 40 of a TxIn and
  offset 8 of a TxOut. The caller supplies script storage separately. The
  legacy projection uses a nil witness slice even for a SegWit transaction.

  Checked claims:
  * A 96-byte input record preserves the outpoint in wire order, the
    script header, the nil witness header and the sequence number.
  * A 32-byte output record preserves all amount bits and the script header.
-/

namespace BtcLean.Impl.ISA.Spend.TxRecord

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment)
open BtcLean.Impl.ISA.Tokenizer (word)

private def inputWord (script : Word) (input : TxIn) : Nat → Word
  | 4 => input.prevout.vout.toBitVec.zeroExtend 64
  | 5 => script
  | 6 | 7 => word input.scriptSig.code.val.length
  | 11 => input.sequence.toBitVec.zeroExtend 64
  | _ => 0

private def outputWord (script : Word) (output : TxOut) : Nat → Word
  | 0 => output.value.toBitVec
  | 1 => script
  | _ => word output.scriptPubKey.code.val.length

/-- Pack one legacy input at the given address with a separately stored script. -/
def inputSegment (base script : Word) (input : TxIn) : Segment :=
  ⟨base, 96, fun j =>
    if hj : j < 32 then
      (input.prevout.txid.val[j]'(by rw [input.prevout.txid.property]; exact hj)).toBitVec
    else (inputWord script input (j / 8) >>> (8 * (j % 8))).truncate 8⟩

/-- Pack one output at the given address with a separately stored script. -/
def outputSegment (base script : Word) (output : TxOut) : Segment :=
  ⟨base, 32, fun j => (outputWord script output (j / 8) >>> (8 * (j % 8))).truncate 8⟩

/-- A Go slice header points at a script with its exact length and capacity. -/
def ScriptAt (m : Memory) (base script : Word) (size : Nat) : Prop :=
  readLE m base 8 = script ∧ readLE m (base + 8) 8 = word size ∧
  readLE m (base + 16) 8 = word size

/-- The in-memory record represents one stripped transaction input. -/
def InputAt (m : Memory) (base script : Word) (input : TxIn) : Prop :=
  (∀ j (hj : j < input.prevout.txid.val.length),
    m (base + word j) = input.prevout.txid.val[j].toBitVec) ∧
  (readLE m (base + 32) 4).truncate 32 = input.prevout.vout.toBitVec ∧
  ScriptAt m (base + 40) script input.scriptSig.code.val.length ∧
  readLE m (base + 64) 8 = 0 ∧ readLE m (base + 72) 8 = 0 ∧
  readLE m (base + 80) 8 = 0 ∧ (readLE m (base + 88) 4).truncate 32 = input.sequence.toBitVec

/-- The in-memory record represents one transaction output. -/
def OutputAt (m : Memory) (base script : Word) (output : TxOut) : Prop :=
  readLE m base 8 = output.value.toBitVec ∧ ScriptAt m (base + 8) script
    output.scriptPubKey.code.val.length

private theorem words {m : Memory} {a v : Word}
    (bytes : ∀ j : Nat, j < 8 → m (a + word j) = (v >>> (8 * j)).truncate 8) :
    readLE m a 8 = v ∧ (readLE m a 4).truncate 32 = v.truncate 32 := by
  have same (n : Nat) (len : n ≤ 8) : storeLE n m a v = m := by
    funext x
    unfold storeLE
    dsimp only
    split
    · rename_i fit
      have h := bytes _ (lt_of_lt_of_le fit len)
      rw [word, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm,
        BitVec.sub_add_cancel] at h
      exact h.symm
    · rfl
  have full : store64 m a v = m := same 8 le_rfl
  exact ⟨full ▸ readLE_store64 m a v, same 4 (by decide) ▸ readLE_store32 m a v⟩

variable {m : Memory} {base script : Word} {input : TxIn} {output : TxOut}

private theorem inputWordAt (i : Nat) (lo : 4 ≤ i) (hi : i < 12)
    (bytes : ∀ j, j < 8 → m (base + word (i * 8 + j)) =
      (inputSegment base script input).byte (i * 8 + j)) :
    readLE m (base + word (i * 8)) 8 = inputWord script input i ∧
    (readLE m (base + word (i * 8)) 4).truncate 32 = (inputWord script input i).truncate 32 := by
  apply words
  intro j hj
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have b := bytes j hj
  dsimp only [inputSegment] at b
  rw [dite_eq_right (by omega), show (i * 8 + j) / 8 = i by omega,
    show (i * 8 + j) % 8 = j by omega] at b
  exact b

/-- Installing the slice header separately preserves every other input field. -/
theorem inputFrom (bytes : ∀ j, j < 96 → (j < 40 ∨ 64 ≤ j) →
    m (base + word j) = (inputSegment base script input).byte j)
    (header : ScriptAt m (base + 40) script input.scriptSig.code.val.length) :
    InputAt m base script input := by
  have atWord (i : Nat) (lo : 4 ≤ i) (hi : i < 12) (out : i = 4 ∨ 8 ≤ i) :=
    inputWordAt (m := m) (base := base) (script := script) (input := input)
      i lo hi fun j hj => bytes _ (by omega) (by omega)
  refine ⟨?_, ?_, header,
    (atWord 8 (by decide) (by decide) (by decide)).1,
    (atWord 9 (by decide) (by decide) (by decide)).1,
    (atWord 10 (by decide) (by decide) (by decide)).1, ?_⟩
  · intro j hj
    have fit := input.prevout.txid.property ▸ hj
    rw [bytes j (by omega) (by omega)]
    simp only [inputSegment, dite_eq_left fit]
  · simpa [inputWord, word] using (atWord 4 (by decide) (by decide) (by decide)).2
  · simpa [inputWord, word] using (atWord 11 (by decide) (by decide) (by decide)).2

/-- Installing a complete input record gives the legacy outpoint, headers and sequence. -/
theorem inputAt (bytes : ∀ j, j < 96 →
    m (base + word j) = (inputSegment base script input).byte j) :
    InputAt m base script input := by
  have atWord (i : Nat) (lo : 4 ≤ i) (hi : i < 12) :=
    inputWordAt (m := m) (base := base) (script := script) (input := input)
      i lo hi fun j hj => bytes _ (by omega)
  refine inputFrom (fun j hj _ => bytes j hj) ⟨(atWord 5 (by decide) (by decide)).1, ?_, ?_⟩
  · rw [BitVec.add_assoc]
    exact (atWord 6 (by decide) (by decide)).1
  · rw [BitVec.add_assoc]
    exact (atWord 7 (by decide) (by decide)).1

/-- Installing a complete output record gives its raw amount and script header. -/
theorem outputAt (bytes : ∀ j, j < 32 →
    m (base + word j) = (outputSegment base script output).byte j) :
    OutputAt m base script output := by
  have atWord (i : Nat) (hi : i < 4) :
      readLE m (base + word (i * 8)) 8 = outputWord script output i := by
    refine (words ?_).1
    intro j hj
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have b := bytes (i * 8 + j) (by omega)
    dsimp only [outputSegment] at b
    rw [show (i * 8 + j) / 8 = i by omega, show (i * 8 + j) % 8 = j by omega] at b
    exact b
  refine ⟨?_, ⟨atWord 1 (by decide), ?_, ?_⟩⟩
  · simpa [word, outputWord] using atWord 0 (by decide)
  · rw [BitVec.add_assoc]
    exact atWord 2 (by decide)
  · rw [BitVec.add_assoc]
    exact atWord 3 (by decide)

end BtcLean.Impl.ISA.Spend.TxRecord
