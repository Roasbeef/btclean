import BtcLean.Impl.ISA.X86.EngineWitnessFindMove

/-!
  # The retained x86-64 deletion interval

  Checked claims:
  * The measured source slice is exactly the interval from the
    last cut to the new token boundary.
  * Concatenating two adjacent intervals retains the same bytes.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment old live window separate outside initial)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

open BtcLean.Impl.ISA.RV64.NewEngine (Loaded SliceAt)

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {v out : State} {m : Memory}

open BtcLean.Impl.Btcd.RiscV (storeLE readLE_store64)
open BtcLean.Impl.ISA.Scan (Framed)

open BtcLean.Impl.ISA.RV64.EngineWitness (prior priorSpan)

variable {z s t u w y result : State} {left right heap : Memory}

variable {body : TxBody} {input : TxIn}

variable {method : UInt8} {b d q r a c p e : State} {scratch temp : Memory}
open BtcLean.Impl.ISA.RV64.EngineWitness (low interval)
open BtcLean.Impl.ISA.RV64 (Span)

variable {x j l k g o : State} {sp ptr ra : Word} {n : Nat}

variable {dest z1 z2 z3 : State} {bytes : List UInt8}

variable {f v1 v2 : State} {idx cut : Nat} {output : List UInt8} {changed : Bool}

variable {len : Nat}

variable {link src : Word}

/-- The retained bytes start at the previous cut and end immediately
before the new comparison position. -/
def findChunk (h : List UInt8) (cut idx : Nat) : List UInt8 :=
  ((Script.payToPubKeyHashScript h).drop cut).take (idx - cut)

/-- The width agrees with the actual cursor difference. -/
theorem findChunk_length (size : h.length = 20) (bound : idx ≤ 25) :
    (findChunk h cut idx).length = idx - cut := by
  rw [findChunk, List.length_take, List.length_drop, keyHashLength size, min_eq_left (by omega)]

/-- Consecutive retained ranges form one contiguous sublist. -/
theorem findChunk_join {a b c : Nat} (ab : a ≤ b) (bc : b ≤ c) :
    findChunk h a b ++ findChunk h b c = findChunk h a c := by
  have parts := List.take_append_drop (b - a) (findChunk h a c)
  unfold findChunk at *
  rw [List.take_take, min_eq_left (by omega), List.drop_take, List.drop_drop,
    Nat.add_sub_of_le ab, show c - a - (b - a) = c - b by omega] at parts
  exact parts

/-- Even the masked pointer in the final empty transfer refers to
a readable interval, with each copied byte from the original script. -/
theorem FindView.chunk (view : FindView h bytes m)
    (source : src = 0x9000 + word (if cut < 25 then cut else 0)) (bound : idx ≤ 25) :
    UserSpan permissions.readable src (idx - cut) ∧
      ∀ i (hi : i < (findChunk h cut idx).length),
        m (src + word i) = (findChunk h cut idx)[i].toBitVec := by
  rw [source]
  have read : UserSpan permissions.readable 0x9000 25 := readable (by decide)
  refine ⟨read.field _ _ (by split <;> omega), ?_⟩
  intro i hi
  have small := hi
  rw [findChunk_length view.size bound] at small
  rw [ite_eq_left (by omega), BitVec.add_assoc, word, word, ← BitVec.ofNat_add]
  simp only [findChunk, List.getElem_take, List.getElem_drop]
  exact view.script _ _

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
