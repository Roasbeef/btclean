import BtcLean.Impl.ISA.RV64.EngineWitnessFindMarked

/-!
  # Resuming the RV64 scanner after an opcode read

  Checked claims:
  * A valid next cursor re-enters the append loop with the old cut.
  * Minus one at offset 25 leads to the final deletion-bit test.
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

/-- The reader has consumed the last cursor. The actual bit and
caller locals still determine the returned script. -/
structure FindLast (h bytes output : List UInt8) (changed : Bool) (s : State) : Prop where
  /-- Both operands and links remain available. -/
  view : FindView h bytes s.mem
  /-- The observed negative result selected the finish path. -/
  pc : s.pc = btcdRV64FindAndDeleteBase + 328
  /-- The original stack and goroutine are restored. -/
  caller : s.regs 2 = findSP ∧ s.regs 27 = 0x6000
  /-- The exhausted cursor and zero remaining length are in memory. -/
  saved : FindLocals 25 output.length changed s.mem
  /-- The retained bytes fit the output. -/
  room : output.length ≤ 25
  /-- The emitted prefix still contains its exact bytes. -/
  stored : ∀ i (hi : i < output.length), s.mem (deletionPtr + word i) = output[i].toBitVec

/-- The ordinary branch reloads the previous cut and output header
before scanning the next opcode. The negative branch reaches +328. -/
theorem FindMarked.resume (mark : FindMarked h bytes idx output changed s) :
    ∃ t, CheckedTrace permissions s t ∧ FindFrame s.mem t.mem ∧
      (if idx = 25 then FindLast h bytes output changed t
       else FindAt h bytes (if idx = 2 then 23 else idx + 1) idx output changed t) := by
  obtain ⟨u, v, entry, mem, result⟩ := mark.invoke
  obtain ⟨pre, ret, steps, _, jump, rfl⟩ := result.ret
  have path : CheckedTrace permissions s ret := entry.trans (steps.tail jump)
  have frame : FindFrame s.mem ret.mem := by rw [result.mem, mem]; exact opEndFrame
  have view := mark.view.after frame
  have saved : FindLocals idx output.length changed ret.mem := by
    rw [result.mem, mem]
    exact mark.saved.opEnd
  have bound : idx ≤ 25 := by
    have cursor := mark.cursor
    simp at cursor
    omega
  have stored : ∀ i (hi : i < output.length),
      ret.mem (deletionPtr + word i) = output[i].toBitVec := by
    intro i hi
    rw [result.mem, mem]
    exact (opEndOutput.byte (separate (by decide) (by decide) (by decide))
      (hi.trans_le (mark.room.trans bound))).trans (mark.stored i hi)
  have code := view.code 4 rfl
  have run : CheckedArrives permissions
      ⟨btcdRV64FindAndDeleteBase + 324, ret.regs, ret.mem⟩ (fun t =>
      t.mem = ret.mem ∧
        (if idx = 25 then FindLast h bytes output changed t
         else FindAt h bytes (if idx = 2 then 23 else idx + 1) idx output changed t)) := by
    have mapped := code.1
    have ex := code.2.1
    rv_block mapped
    rw [result.value, opEndValue]
    by_cases last : idx = 25
    · subst idx
      rw [ite_eq_left rfl, ite_eq_right (by decide)]
      exact ⟨_, .refl, rfl, view, rfl, result.caller, saved, mark.room, stored⟩
    have cursor := mark.cursor
    have small : (if idx = 2 then 23 else idx + 1) < 2 ^ 63 := by split <;> omega
    rw [ite_eq_right last, ite_eq_left (by rw [word_signed small]; simp; split <;> omega)]
    simp only [ite_eq_right last]
    rv_block mapped 122
    obtain ⟨bit, len, cap, cut, _, ptr⟩ := saved
    rw [result.caller.1, cut, cap, len, ptr, bit]
    rw [result.value, opEndValue, ite_eq_right last]
    refine ⟨⟨by decide, readable (by decide)⟩, ⟨by decide, readable (by decide)⟩,
      ⟨by decide, readable (by decide)⟩, ⟨by decide, readable (by decide)⟩,
      ⟨by decide, readable (by decide)⟩, _, .refl, rfl, view, rfl, result.caller,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_, ⟨mark.room, ?_⟩, stored⟩
    · simp at cursor ⊢
      split <;> omega
    split <;> omega
  rw [← result.pc] at run
  obtain ⟨t, more, same, answer⟩ := run
  exact ⟨t, path.trans more, by rw [same]; exact frame, answer⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
