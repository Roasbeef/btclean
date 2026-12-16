import SailExecuteKeyHashSpend
import BtcLean.Impl.ISA.Spend.LegacyHashAllFields

/-!
  # Two observed Hash160 calls on the selected third input

  Only byte 70 of the two unlocking scripts differs. Read that byte
  from the reached memory as well as the slice's address, length and
  capacity. The signature verdict is still ahead.

  Checked claims:
  * Both inputs pass the 65-byte key at 0xc049 with capacity 65.
  * The signature byte at 0xc046 is 0x56 in the first call and 0x57
    in the second.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open EngineWitness (live)
open Spend.LegacyHashExample

set_option maxRecDepth 65536

variable {m : Memory} {i count : Nat} {sig pk h : List UInt8}
  {signature key : Script.Token} {s t u w : State}
  {body : TxBody} {tx : Tx} {input : TxIn} {coins : List Coin} {coin : Coin}

/-- The selected input bytes remain available at their original
address when the hash helper receives its slice. -/
theorem HashSelected.unlocking (run : HashSelected tx coins i input coin h signature key t)
    (j : Nat) (hj : j < input.scriptSig.code.val.length) :
    t.mem (0xc000 + word j) = input.scriptSig.code.val[j].toBitVec := by
  obtain ⟨_, _, start, _, _, _, body⟩ := run
  have index := start.inputAt
  rw [List.getElem?_eq_getElem body.valid] at index
  have bytes := (body.input i body.valid).2.2
  rw [Spend.TxFixture.inputScript, ite_eq_left rfl, Option.some.inj index] at bytes
  exact bytes j hj

/-- The signature byte at offset 70 and the complete public key
argument are observed together in one paired client state. -/
def HashExample (f : Fixture) (byte : BitVec 8) : Prop :=
  ∃ t, HashSelected f.tx allCoins 2 f.input f.coin f.hash f.signature f.key t ∧
    t.pc = btcdRV64Hash160Base ∧ t.mem 0xc046 = byte ∧
    t.regs 10 = 0xc049 ∧ t.regs 11 = 65 ∧ t.regs 12 = 65 ∧
    ∀ j (hj : j < f.key.data.length), t.mem (t.regs 10 + word j) = f.key.data[j].toBitVec

private theorem hashExample {f : Fixture} (fields : AllFields f) {byte : UInt8}
    (atByte : f.input.scriptSig.code.val[70]? = some byte)
    (ptr : Tokenizer.sliceBase 0xc000 f.signature.byteSize f.input.scriptSig.code.val.length
      f.key.opcode = 0xc049)
    (len : word f.key.data.length = 65)
    (cap : Tokenizer.sliceCapacity f.signature.byteSize f.input.scriptSig.code.val.length
      f.key.opcode = 65) : HashExample f byte.toBitVec := by
  obtain ⟨⟨_, weight, member⟩, _, spent, _⟩ := fields
  obtain ⟨t, reached⟩ := hash_of_weight weight member f.selected spent f.seq f.pk f.size
  obtain ⟨pc, _, address, n, limit, keyBytes, _⟩ := reached.arguments
  obtain ⟨ok, eq⟩ := List.getElem?_eq_some_iff.mp atByte
  have observed := reached.unlocking 70 ok
  rw [eq] at observed
  exact ⟨t, reached, pc, observed, address.trans ptr, n.trans len, limit.trans cap, keyBytes⟩

/-- With one signature byte changed, the Hash160 calls have the
same key slice arguments and distinct live signature bytes. -/
theorem hashExamples : HashExample signedAll 0x56 ∧ HashExample invalidAll 0x57 :=
  ⟨hashExample signedAll_fields all_scripts.2.1 (by decide +kernel)
    (by decide +kernel) (by decide +kernel),
    hashExample invalidAll_fields all_scripts.2.2.1 (by decide +kernel)
      (by decide +kernel) (by decide +kernel)⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.HashSelected.unlocking
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.hashExamples

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
