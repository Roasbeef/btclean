import BtcLean.Impl.ISA.RV64.EngineWitnessPatternReply

/-!
  # The RV64 signature length field in a fresh byte slice

  Checked claims:
  * The one-, two- and three-byte stores place exactly the independent
    signature header in memory. No byte beyond the field changes.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {i : Nat} {sig h : List UInt8} {signature key : Script.Token}
  {body : TxBody} {input : TxIn} {method : UInt8}
  {m heap : Memory} {a s t u v w out : State}

variable {y b d z r x j k l : State} {bytes : List UInt8}
variable {sp buf : Word} {n : Nat} {scratch : Memory}

/-- The three possible byte-store sequences emit a direct push,
PUSHDATA1 or PUSHDATA2 with the low length byte first. -/
def patternHeader (m : Memory) (n : Nat) : Memory :=
  if n ≤ 75 then storeLE 1 m (patternPtr + 0) (word n)
  else
    let mark := storeLE 1 m (patternPtr + 0) (if n ≤ 255 then 76 else 77)
    let low := storeLE 1 mark (patternPtr + 1) (word n)
    if n ≤ 255 then low else storeLE 1 low (patternPtr + 2) (word n >>> 8)

/-- The header stores affect only the exact encoded length field. -/
theorem patternHeader_frame (limit : bytes.length ≤ 520) :
    Framed m (patternHeader m bytes.length) patternPtr (signatureHeader bytes).length := by
  rw [patternHeader, signatureHeader_length limit]
  split_ifs <;> repeat' first | apply Framed.write (by decide) | exact fun _ _ _ => rfl

private theorem lowByte (n : Nat) : (word n).truncate 8 = (UInt8.ofNat n).toBitVec := by
  rw [word, BitVec.truncate, BitVec.setWidth_ofNat_of_le (by decide)]
  rfl

private theorem highByte (n : Nat) (bound : n ≤ 520) :
    (word n >>> 8).truncate 8 = (UInt8.ofNat (n / 256)).toBitVec := by
  have div : word n >>> 8 = word (n / 256) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, word, word, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [div, lowByte]

/-- Every length byte at its measured offset is the corresponding
byte of the independent Script encoding. -/
theorem patternHeader_bytes (limit : bytes.length ≤ 520) :
    ∀ i (hi : i < (signatureHeader bytes).length),
    patternHeader m bytes.length (patternPtr + word i) = (signatureHeader bytes)[i].toBitVec := by
  rw [patternHeader, signatureHeader_eq limit]
  split_ifs <;> intro i hi <;> simp only [List.length_cons, List.length_nil] at hi
  all_goals
    interval_cases i <;>
      simp (disch := decide) only [storeLE, ite_eq_left, ite_eq_right,
        show word 0 = 0 from rfl, show word 1 = 1 from rfl, show word 2 = 2 from rfl,
        BitVec.sub_self] <;>
      first | rfl | exact lowByte _ | exact highByte _ limit

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
