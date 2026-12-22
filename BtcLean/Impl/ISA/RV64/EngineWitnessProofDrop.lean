import BtcLean.Impl.ISA.RV64.EngineWitnessProofStep
import BtcLean.Impl.ISA.RV64.EngineWitnessSigRejected
import BtcLean.Impl.ISA.RV64.ExecutePayloadObserve
import BtcLean.Impl.ISA.RV64.ExecutePositiveReturn

/-!
  # RV64 Step preserves the true result through DropN

  Checked claims:
  * The final ordinal increment and the discarded DropN error miss the result.
  * The checked Step return preserves both the one-byte slice and its data.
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

/-- The ignored DropN error uses a separate conversion object. Step and
the execution loop carry the actual byte to the final condition call. -/
theorem ProofStep.conditionWith {init : Nat → Word} {bits : Word}
    (state : ProofStep m i sig h true a e f result init bits)
    (ok : Segment.Installed m
      (DigestLayout.parts i count sig (Script.payToPubKeyHashScript h)))
    (size : h.length = 20) :
    ∃ v, ViaConversion permissions (prior 5) respond
        (btcdRV64DropNBase + 82) 28 0x5b0457 46 result v ∧
      PayloadCondition live m old (window 0) (window 2) 0x5000 0x6000 acceptedPtr 1 1 v ∧
      readLE v.mem acceptedPtr 1 = 1 := by
  let r := Split.regs i (Script.payToPubKeyHashScript h)
  obtain ⟨_, _, _, after, slice, bit, _, ⟨_, _, _, _, success⟩, ctrl⟩ := state
  have single : SingletonData live m old (window 0) (window 2) 0x5000 acceptedPtr 1 1
      result.mem := after.singleData slice ctrl success
  obtain ⟨images, ctx⟩ := lockingContextIn size ok
  have drop := (terminalImages ok).1
  have env := (DigestLayout.setupIn ok).1
  have image := DigestLayout.imageIn ok
  have engine := (returnedFrame success).engine
  have frame : Clear old (window 0) 440 := clear (by decide) (by decide)
  have item : Clear old (window 2) 24 := clear (by decide) (by decide)
  have gap : DisjointRead (window 2) 24 (window 0) 440 :=
    separate (by decide) (by decide) (by decide)
  have support := frameAccess image ctx
  nth_rw 1 [← keyHashLength size] at after
  obtain ⟨w, run, call⟩ := after.drop ctx env images engine
    ((keyHashLength size).le.trans (by decide)) (by decide)
  obtain ⟨u, via, dropped⟩ := call.run run
    (engine.preserved after.kept (Framed.write (by decide) (fun _ _ _ => rfl)))
    env drop support stackClear dropLive.original dropLive.link (conversion result)
  have data := single.dropped dropped engine dropLive frame item gap stackClear
  have kept : readLE u.mem acceptedPtr 1 = 1 := by
    rw [dropped.2.2.2.2.2.2.2 _ _ (priorSpan (by decide))
      (separate (by decide) (by decide) (by decide)), DisjointRead.read_store, readByte, bit rfl]
    · rfl
    exact separate (by decide) (by decide) (by decide)
  obtain ⟨_, b, checked, _, back, done, mem⟩ :=
    data.finishExact (r := r) dropped.1 (dropped.2.1.trans (drop_top old)) dropped.2.2.1
      engine gap env images support frame
  obtain ⟨v, test, cond, same⟩ := done.checkExact env images support
  refine ⟨v, via.append ((checked.tail back).trans test), cond, ?_⟩
  rw [same, mem, completedStep_framed _ _ _ _ (separate (by decide) (by decide) (by decide)),
    kept]

/-- The clear-flag caller also reaches the final condition with the stored byte. -/
theorem ProofStep.condition (state : ProofStep m i sig h true a e f result)
    (ok : Segment.Installed m
      (DigestLayout.parts i count sig (Script.payToPubKeyHashScript h)))
    (size : h.length = 20) :
    ∃ v, ViaConversion permissions (prior 5) respond
        (btcdRV64DropNBase + 82) 28 0x5b0457 46 result v ∧
      PayloadCondition live m old (window 0) (window 2) 0x5000 0x6000 acceptedPtr 1 1 v ∧
      readLE v.mem acceptedPtr 1 = 1 :=
  state.conditionWith ok size

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
