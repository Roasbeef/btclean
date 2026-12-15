import BtcLean.Impl.ISA.RV64.EngineWitnessFindTesting

/-!
  # The complete RV64 prefix test at a script boundary

  Checked claims:
  * A match skips exactly the push at two and repeats the actual
    comparison at 23 before reading another opcode.
  * A miss preserves the current cursor and the earlier deletion
    bit. Either way the output is unchanged.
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

/-- At a match the linked loop skips the push and checks again
at 23. No match is possible there. Every other case enters the
reader with its original cursor and deletion bit. -/
theorem FindTesting.mark (test : FindTesting h bytes idx output changed s) :
    ∃ t, CheckedTrace permissions s t ∧ FindFrame s.mem t.mem ∧
      FindMarked h bytes (if idx = 2 ∧ bytes = h then 23 else idx) output
        (if idx = 2 ∧ bytes = h then true else changed) t := by
  obtain ⟨u, path, first, miss | hit⟩ := test.once
  · rw [ite_eq_right miss.1, ite_eq_right miss.1]
    exact ⟨u, path, first, miss.2⟩
  rw [ite_eq_left hit.1, ite_eq_left hit.1]
  obtain ⟨t, repeatTest, last, done | impossible⟩ := hit.2.once
  · exact ⟨t, path.trans repeatTest, first.trans last, done.2⟩
  exact False.elim ((by decide : 23 ≠ (2 : Nat)) impossible.1.1)

/-- The measured prefix test and opcode read reach the next
iteration or the terminal branch, with the output prefix intact. -/
theorem FindTesting.advance (test : FindTesting h bytes idx output changed s) :
    let cut := if idx = 2 ∧ bytes = h then 23 else idx
    let bit := if idx = 2 ∧ bytes = h then true else changed
    ∃ t, CheckedTrace permissions s t ∧ FindFrame s.mem t.mem ∧
      (if cut = 25 then FindLast h bytes output bit t
       else FindAt h bytes (if cut = 2 then 23 else cut + 1) cut output bit t) := by
  obtain ⟨u, path, first, mark⟩ := test.mark
  obtain ⟨t, more, second, result⟩ := mark.resume
  exact ⟨t, path.trans more, first.trans second, result⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
