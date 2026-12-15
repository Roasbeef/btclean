import BtcLean.Impl.ISA.RV64.EngineWitnessFindMove

/-!
  # Bytes retained between two RV64 deletion cursors

  Checked claims:
  * The source length is the distance between the two positions.
  * Each requested byte is the byte of the original selected program
    at the corresponding position, including the zero-length case.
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

variable {f g c e : State} {idx len : Nat}

variable {output : List UInt8} {changed : Bool}

variable {cut : Nat} {link : Word}

/-- The scanner copies from the last unretained position up to this cursor. -/
def findChunk (h : List UInt8) (cut idx : Nat) : List UInt8 :=
  ((Script.payToPubKeyHashScript h).drop cut).take (idx - cut)

/-- All requested bytes fit in the measured script. -/
theorem findChunk_length (size : h.length = 20) (bound : idx ≤ 25) :
    (findChunk h cut idx).length = idx - cut := by
  rw [findChunk, List.length_take, List.length_drop, keyHashLength size, min_eq_left (by omega)]

/-- The masked source offset selects the exact retained bytes, and
every such byte is readable under the original permissions. -/
theorem FindView.chunk (view : FindView h bytes m)
    (src : buf = 0x9000 + word (if cut < 25 then cut else 0)) (bound : idx ≤ 25) :
    Span permissions.readable buf (idx - cut) ∧
      ∀ i (hi : i < (findChunk h cut idx).length),
        m (buf + word i) = (findChunk h cut idx)[i].toBitVec := by
  rw [src]
  have read : Span permissions.readable 0x9000 25 := readable (by decide)
  refine ⟨read.field _ _ (by split <;> omega), ?_⟩
  intro i hi
  have small := hi
  rw [findChunk_length view.size bound] at small
  rw [ite_eq_left (by omega), BitVec.add_assoc, word, word, ← BitVec.ofNat_add]
  simp only [findChunk, List.getElem_take, List.getElem_drop]
  exact view.script _ _

/-- Appending this interval fits within the measured 25-byte allocation. -/
theorem findChunk_room (size : h.length = 20) (bound : idx ≤ 25)
    (fit : output.length ≤ cut) (before : cut ≤ idx) :
    (output ++ findChunk h cut idx).length ≤ idx := by
  rw [List.length_append, findChunk_length size bound]
  omega

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
