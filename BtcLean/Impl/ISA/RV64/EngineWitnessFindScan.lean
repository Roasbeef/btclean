import BtcLean.Impl.ISA.RV64.EngineWitnessFindEmit

/-!
  # The RV64 token scan of a selected key-hash script

  Checked claims:
  * Adjacent emitted intervals join into the original script slice.
  * The five instruction positions and the end cursor reach the final
    branch with the independent deletion bytes and exact change bit.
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

/-- Two adjacent copy intervals form the original script interval. -/
theorem findChunk_join {a b c : Nat} (ab : a ≤ b) (bc : b ≤ c) :
    findChunk h a b ++ findChunk h b c = findChunk h a c := by
  have parts := List.take_append_drop (b - a) (findChunk h a c)
  unfold findChunk at *
  rw [List.take_take, min_eq_left (by omega), List.drop_take, List.drop_drop,
    Nat.add_sub_of_le ab, show c - a - (b - a) = c - b by omega] at parts
  exact parts

/-- The CHECKSIG cursor and the terminal cursor append the
two-byte suffix and enter the final branch with the same change bit. -/
theorem FindAt.suffix (state : FindAt h bytes 24 23 output changed s) :
    ∃ t, FindTrace s t ∧ FindFrame s.mem t.mem ∧
      FindLast h bytes (output ++ findChunk h 23 25) changed t := by
  obtain ⟨u, path, frame, next⟩ := state.step
  simp only [Nat.reduceEqDiff, false_and, ↓reduceIte, Nat.reduceAdd] at next
  obtain ⟨t, last, kept, result⟩ := next.step
  simp only [Nat.reduceEqDiff, false_and, ↓reduceIte, List.append_assoc] at result
  rw [findChunk_join (by decide) (by decide)] at result
  exact ⟨t, path.trans last, frame.trans kept, result⟩

/-- Each comparison starts at a token boundary. The checked scan
stops at the end with the exact independent deletion result. -/
theorem FindAt.scan (state : FindAt h bytes 0 0 [] false s) :
    ∃ t, FindTrace s t ∧ FindFrame s.mem t.mem ∧
      FindLast h bytes (keyHashCode h bytes) (decide (bytes = h)) t := by
  obtain ⟨u, p, f, one⟩ := state.step
  simp only [OfNat.zero_ne_ofNat, false_and, ↓reduceIte, zero_add, List.nil_append] at one
  obtain ⟨v, q, g, two⟩ := one.step
  simp only [OfNat.one_ne_ofNat, false_and, ↓reduceIte, Nat.reduceAdd] at two
  rw [findChunk_join (by decide) (by decide)] at two
  obtain ⟨w, r, j, test⟩ := two.step
  rw [findChunk_join (by decide) (by decide)] at test
  have beginPath := (p.trans q).trans r
  have beginFrame := (f.trans g).trans j
  have size := state.view.size
  by_cases same : bytes = h
  · subst bytes
    simp only [and_self, ↓reduceIte, Nat.reduceEqDiff, Nat.reduceAdd] at test
    obtain ⟨t, last, frame, final⟩ := test.suffix
    have parts : findChunk h 0 2 ++ findChunk h 23 25 = keyHashCode h h := by
      rw [findChunk, findChunk, keyHashCode, ite_eq_left rfl, keyHashTail size,
        keyHashEncoding size]
      rfl
    rw [parts] at final
    rw [decide_eq_true rfl]
    exact ⟨t, beginPath.trans last, beginFrame.trans frame, final⟩
  simp only [same, and_false, ↓reduceIte, Nat.reduceEqDiff] at test
  obtain ⟨y, step, kept, next⟩ := test.step
  simp only [Nat.reduceEqDiff, false_and, ↓reduceIte, Nat.reduceAdd] at next
  rw [findChunk_join (by decide) (by decide)] at next
  obtain ⟨t, last, frame, final⟩ := next.suffix
  rw [findChunk_join (by decide) (by decide)] at final
  have full : findChunk h 0 25 = keyHashCode h bytes := by
    rw [findChunk, keyHashCode, ite_eq_right same, List.drop_zero, Nat.sub_zero,
      List.take_of_length_le (keyHashLength size).le]
  rw [full] at final
  rw [decide_eq_false same]
  exact ⟨t, (beginPath.trans step).trans last, (beginFrame.trans kept).trans frame, final⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
