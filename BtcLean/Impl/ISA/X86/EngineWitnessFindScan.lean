import BtcLean.Impl.ISA.X86.EngineWitnessFindEmit

/-!
  # The complete x86-64 scan for a signature push

  Checked claims:
  * The terminal buffer contains the original program, or four
    bytes if the encoded signature matched the hash push.
  * The saved flag is true exactly in that second case.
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

/-- Starting at the CHECKSIG byte appends the two final opcodes
and preserves the flag at the end-of-script test. -/
theorem FindAt.suffix (state : FindAt h bytes 24 23 output changed s) :
    ∃ t, FindTrace s t ∧ FindFrame s.mem t.mem ∧
      FindLast h bytes (output ++ findChunk h 23 25) changed t := by
  obtain ⟨u, first, frame, last⟩ := state.step
  simp only [Nat.reduceEqDiff, false_and, ↓reduceIte, Nat.reduceAdd] at last
  obtain ⟨t, step, kept, finish⟩ := last.step
  simp only [Nat.reduceEqDiff, false_and, ↓reduceIte, List.append_assoc] at finish
  rw [findChunk_join (by decide) (by decide)] at finish
  exact ⟨t, first.trans step, frame.trans kept, finish⟩

/-- The measured loop reaches its final flag test with all bytes
of the independently specified script code and the exact flag. -/
theorem FindAt.scan (state : FindAt h bytes 0 0 [] false s) :
    ∃ t, FindTrace s t ∧ FindFrame s.mem t.mem ∧
      FindLast h bytes (keyHashCode h bytes) (decide (bytes = h)) t := by
  obtain ⟨u, start, first, dup⟩ := state.step
  simp only [OfNat.zero_ne_ofNat, false_and, ↓reduceIte, zero_add, List.nil_append] at dup
  obtain ⟨v, next, second, hash⟩ := dup.step
  simp only [OfNat.one_ne_ofNat, false_and, ↓reduceIte, Nat.reduceAdd] at hash
  rw [findChunk_join (by decide) (by decide)] at hash
  obtain ⟨w, step, third, push⟩ := hash.step
  rw [findChunk_join (by decide) (by decide)] at push
  have trace := (start.trans next).trans step
  have frame := (first.trans second).trans third
  have size := state.view.size
  by_cases hit : bytes = h
  · subst bytes
    simp only [and_self, ↓reduceIte, Nat.reduceEqDiff, Nat.reduceAdd] at push
    obtain ⟨t, suffix, kept, last⟩ := push.suffix
    have result : findChunk h 0 2 ++ findChunk h 23 25 = keyHashCode h h := by
      rw [findChunk, findChunk, keyHashCode, ite_eq_left rfl, keyHashTail size,
        keyHashEncoding size]
      rfl
    rw [result] at last
    rw [decide_eq_true rfl]
    exact ⟨t, trace.trans suffix, frame.trans kept, last⟩
  simp only [hit, and_false, ↓reduceIte, Nat.reduceEqDiff] at push
  obtain ⟨y, pass, keep, equal⟩ := push.step
  simp only [Nat.reduceEqDiff, false_and, ↓reduceIte, Nat.reduceAdd] at equal
  rw [findChunk_join (by decide) (by decide)] at equal
  obtain ⟨t, tail, kept, last⟩ := equal.suffix
  rw [findChunk_join (by decide) (by decide)] at last
  have result : findChunk h 0 25 = keyHashCode h bytes := by
    rw [findChunk, keyHashCode, ite_eq_right hit, List.drop_zero, Nat.sub_zero,
      List.take_of_length_le (keyHashLength size).le]
  rw [result] at last
  rw [decide_eq_false hit]
  exact ⟨t, (trace.trans pass).trans tail, (frame.trans keep).trans kept, last⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
