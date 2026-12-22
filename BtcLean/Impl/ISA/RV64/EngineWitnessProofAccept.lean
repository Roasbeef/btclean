import BtcLean.Impl.ISA.RV64.EngineWitnessProofDrop

/-!
  # The public RV64 Execute return accepts the measured true item

  Checked claims:
  * The final condition observes precisely the one-byte result.
  * The checked public return leaves the final depth zero and the byte intact.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {m heap scratch : Memory} {t c a b u v : State}
  {body : TxBody} {i : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}

open BtcLean.Script.Sighash

variable {y z j s w x : State} {h sig : List UInt8} {input : TxIn}
  {signature key : Script.Token} {tx : Tx}

variable {d e f g k : State}

variable {result : State} {count : Nat}

/-- After the conversion required by DropN, the public Execute caller
receives nil, the empty stack and the original verified byte. -/
def VerifierAccepted (m : Memory) (result : State) : Prop :=
  ∃ before t, ViaConversion permissions (prior 5) respond
      (btcdRV64DropNBase + 82) 28 0x5b0457 46 result before ∧
    (∃ n, fetch before = some (.jalr 0 1 0, n)) ∧ CheckedStep permissions before t ∧
    PushReturned live m old (window 0) 0x5000 0x6000 0 true t ∧ t.mem acceptedPtr = 1

/-- The actual result byte supplies the payload for PopBool. The
condition, loop and wrapper return nil, preserving the byte even
after the stack has been emptied. -/
theorem ProofStep.acceptWith {init : Nat → Word} {bits : Word}
    (state : ProofStep m i sig h true a e f result init bits)
    (ok : Segment.Installed m
      (DigestLayout.parts i count sig (Script.payToPubKeyHashScript h)))
    (size : h.length = 20) : VerifierAccepted m result := by
  let r := Split.regs i (Script.payToPubKeyHashScript h)
  obtain ⟨v, via, cond, bit⟩ := state.conditionWith ok size
  obtain ⟨_, _, _, _, _, _, _, ⟨_, _, _, _, success⟩, _⟩ := state
  obtain ⟨images, ctx⟩ := lockingContextIn size ok
  have checks := (terminalImages ok).2
  have env := (DigestLayout.setupIn ok).1
  have support := frameAccess (DigestLayout.imageIn ok) ctx
  have engine := (returnedFrame success).engine
  have frame : Clear old (window 0) 440 := clear (by decide) (by decide)
  have item : Clear old (window 2) 24 := clear (by decide) (by decide)
  have view : v.mem acceptedPtr = 1 := by
    rw [readByte] at bit
    simpa using congrArg (BitVec.truncate 8) bit
  have gap : DisjointRead (base old) 296 acceptedPtr 1 :=
    separate (by decide) (by decide) (by decide)
  obtain ⟨p, path, pop⟩ :=
    PayloadCondition.observeAt (r := r) (bytes := [1]) cond engine (readable (by decide))
      (by decide) (readable (by decide)) gap (separate (by decide) (by decide) (by decide))
      (by decide) (by
        intro j hj
        obtain rfl : j = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hj)
        simpa [word] using view) env checks support frame item stackClear
  have yes : PoppedTrue v.mem (base old) (window 0) 0x6000 p := pop
  have saved := cond.2.2.2.2.2.2
  obtain ⟨before, t, run, decoded, last, accepted, mem⟩ :=
    yes.finishExact saved.1 saved.2.2.2.2 engine frame stackClear images checks
      (readable (by decide)) (by decide) (by decide)
  obtain ⟨dest, caller, thread, tag, obj, depth, keep, observes⟩ := accepted
  refine ⟨before, t, via.append (path.trans run), decoded, last,
    ⟨dest, caller, thread, ⟨tag, obj⟩, depth, keep, observes⟩, ?_⟩
  have actual : readLE t.mem acceptedPtr 1 = 1 := by
    rw [mem, yes.2.2.2.2.2.2, falseMemory,
      popped_read (vm := window 0 + 288) (sp := base old + 48)
      (separate (by decide) (by decide) (by decide))
      (separate (by decide) (by decide) (by decide)), beforePop_framed _ _ _ _ gap, bit]
  rw [readByte] at actual
  simpa using congrArg (BitVec.truncate 8) actual

/-- The clear-flag caller receives nil after popping the true item. -/
theorem ProofStep.accept (state : ProofStep m i sig h true a e f result)
    (ok : Segment.Installed m
      (DigestLayout.parts i count sig (Script.payToPubKeyHashScript h)))
    (size : h.length = 20) : VerifierAccepted m result :=
  state.acceptWith ok size

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
