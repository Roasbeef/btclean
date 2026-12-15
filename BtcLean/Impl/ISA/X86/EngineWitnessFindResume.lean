import BtcLean.Impl.ISA.X86.EngineWitnessFindMarked

/-!
  # Resuming the x86-64 legacy deletion scan

  Checked claims:
  * The signed return selects the final change test at exhaustion
    or reloads the current output and both live cursors.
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

/-- The exhausted reader has returned minus one. All saved fields
are still available at the first instruction of the final branch. -/
structure FindLast (h bytes output : List UInt8) (changed : Bool) (s : State) : Prop where
  /-- The original operands and caller links remain available. -/
  view : FindView h bytes s.mem
  /-- The next block checks the saved deletion flag. -/
  pc : s.pc = btcdAMD64FindAndDeleteBase + 536
  /-- The reader restored the original frame. -/
  caller : s.regs 4 = findSP + 8 ∧ s.regs 5 = findSP + 120 ∧ s.regs 14 = 0x6000 ∧
    s.regs 46 = 0 ∧ s.regs 47 = 0
  /-- There is no remaining script suffix. -/
  saved : FindLocals 25 output.length changed s.mem
  /-- The output still fits the allocated capacity. -/
  room : output.length ≤ 25
  /-- The retained prefix is in the output buffer. -/
  stored : ∀ i (hi : i < output.length), s.mem (deletedPtr + word i) = output[i].toBitVec

/-- Each ordinary result reloads the output and previous cut before
the next iteration. Minus one selects the terminal branch. -/
theorem FindMarked.resume (mark : FindMarked h bytes idx output changed s) :
    ∃ t, CheckedTrace permissions s t ∧ FindFrame s.mem t.mem ∧
      (if idx = 25 then FindLast h bytes output changed t
       else FindAt h bytes (if idx = 2 then 23 else idx + 1) idx output changed t) := by
  obtain ⟨v, path, frame, view, saved, stored, pc, value, caller⟩ := mark.invoke
  have code := view.code.code 3 rfl
  have run : CheckedArrives permissions
      ⟨btcdAMD64FindAndDeleteBase + 527, v.regs, v.flags, v.mem, v.fsBase⟩ (fun t =>
      t.mem = v.mem ∧
        (if idx = 25 then FindLast h bytes output changed t
         else FindAt h bytes (if idx = 2 then 23 else idx + 1) idx output changed t)) := by
    have mapped := code.1
    have ex := code.2.1
    x86_block mapped
    rw [value, opEndValue]
    by_cases last : idx = 25
    · subst idx
      rw [ite_eq_left rfl, ite_eq_right (by decide)]
      simp only
      exact ⟨by dsimp only; decide, _, .refl, rfl, view, rfl, caller, saved, mark.room, stored⟩
    have cursor := mark.cursor
    simp at cursor
    have small : (if idx = 2 then 23 else idx + 1) < 2 ^ 63 := by split <;> omega
    rw [ite_eq_right last, ite_eq_left (by rw [word_signed small]; simp; split <;> omega)]
    simp only [ite_eq_right last]
    x86_block mapped 153
    obtain ⟨bit, len, cap, cut, _, ptr⟩ := saved
    have add (x : Word) : 0 + x = x := BitVec.zero_add x
    simp only [caller.1, add, BitVec.add_assoc, BitVec.reduceAdd]
    refine ⟨readable (by decide), readable (by decide), readable (by decide),
      readable (by decide), readable (by decide), by dsimp only; decide, _, .refl,
      rfl, view, rfl, caller,
      ⟨?_, cut, cap, len, bit, ptr⟩, ?_, ⟨mark.room, ?_⟩, stored⟩
    · rw [opEndValue, ite_eq_right last] at value
      exact value
    · simp
      split <;> omega
    split <;> omega
  rw [← pc] at run
  obtain ⟨_, t, more, same, result⟩ := run
  exact ⟨t, path.trans more, by rw [same]; exact frame, result⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
