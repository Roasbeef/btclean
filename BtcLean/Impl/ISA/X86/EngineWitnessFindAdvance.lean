import BtcLean.Impl.ISA.X86.EngineWitnessFindTesting

/-!
  # Advancing after a comparison in the x86-64 scan

  Checked claims:
  * Every comparison sequence reaches the opcode reader, including
    the immediate second test after removing a signature push.
  * The original cursor, hit bit and retained prefix determine
    the next iteration or terminal state.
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

/-- A hit can only occur at offset two. The remaining two bytes at
23 fail the next length guard, so no second deletion is possible. -/
theorem FindTesting.mark (test : FindTesting h bytes idx output changed s) :
    ∃ t, CheckedTrace permissions s t ∧ FindFrame s.mem t.mem ∧
      FindMarked h bytes (if idx = 2 ∧ bytes = h then 23 else idx) output
        (if idx = 2 ∧ bytes = h then true else changed) t := by
  obtain ⟨u, first, frame, miss | hit⟩ := test.once
  · rw [ite_eq_right miss.1, ite_eq_right miss.1]
    exact ⟨u, first, frame, miss.2⟩
  rw [ite_eq_left hit.1, ite_eq_left hit.1]
  obtain ⟨t, next, more, done | impossible⟩ := hit.2.once
  · exact ⟨t, first.trans next, frame.trans more, done.2⟩
  exact ((by decide : 23 ≠ (2 : Nat)) impossible.1.1).elim

/-- The checked prefix comparisons and opcode reader together
advance the cursor and preserve every previously emitted byte. -/
theorem FindTesting.advance (test : FindTesting h bytes idx output changed s) :
    let cut := if idx = 2 ∧ bytes = h then 23 else idx
    let bit := if idx = 2 ∧ bytes = h then true else changed
    ∃ t, CheckedTrace permissions s t ∧ FindFrame s.mem t.mem ∧
      (if cut = 25 then FindLast h bytes output bit t
       else FindAt h bytes (if cut = 2 then 23 else cut + 1) cut output bit t) := by
  obtain ⟨u, first, frame, marked⟩ := test.mark
  obtain ⟨t, last, more, done⟩ := marked.resume
  exact ⟨t, first.trans last, frame.trans more, done⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
