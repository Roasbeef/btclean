import SailExecuteKeyDispatch

/-!
  # Sail from the selected input through the OP_HASH160 call

  Each checked client instruction retires in Sail. The four constructor
  allocations and the conversion service keep their checked call and
  response conditions, with the same reached states on either side.

  Checked claims:
  * A checked dispatch from the paired constructor also has a paired
    execution of the script switch, DUP and dispatch instructions.
  * The reached handler sees the real link, second script, opcode
    index one and an operation count of two.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open EngineWitness (respond prior)
open PushFixture (ram ordinary)
open Spend (PushSequence)
open EngineWitness (Segment)
open Execute (invoke)

set_option maxRecDepth 65536

variable {m : Memory} {i count : Nat} {sig pk h : List UInt8}
  {signature key : Script.Token} {s t u w : State}

/-- The paired constructor, first conversion, DUP and next opcode
dispatch all refer to the same checked client states. -/
def Paired (m : Memory) (i : Nat) (sig h : List UInt8) (signature key : Script.Token)
    (w : State) : Prop :=
  let pk := Script.payToPubKeyHashScript h
  ∃ s u t, Constructed m i sig pk s ∧
    Dispatched m sig pk signature key s u t w ∧
    PairedConversion ram DupImages (prior 5) respond (btcdRV64DropNBase + 82)
      28 0x5b0457 46 (invoke s 0x5000) u ∧
    Relation.ReflTransGen (PairedIn ram DupImages) u t ∧
    Relation.ReflTransGen (PairedIn ram DupImages) t w ∧
    Loaded ram DupImages w.mem

/-- Every checked OP_HASH160 entry from the constructor has matching
Sail steps, with the original conversion at the same reached state. -/
theorem Dispatched.paired
    (run : Dispatched m sig (Script.payToPubKeyHashScript h) signature key s u t w)
    (built : Constructed m i sig (Script.payToPubKeyHashScript h) s)
    (valid : i < count) (fit : count ≤ 2 ^ 21)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20)
    (ok : Segment.Installed m
      (EngineWitness.DigestLayout.parts i count sig (Script.payToPubKeyHashScript h))) :
    Paired m i sig h signature key w := by
  obtain ⟨loaded, safe⟩ := built.loaded valid fit unlock size ok
  obtain ⟨⟨via, first, _, path, ready, _⟩, step, post⟩ := id run
  obtain ⟨converted, text⟩ :=
    paired_conversion ordinary dup_gap (s := invoke s 0x5000) loaded safe via
      (by rw [first.pc]; decide)
  have copy := paired_segment ordinary dup_gap text path (by rw [ready.pc]; decide)
  have entry := paired_segment ordinary dup_gap (text.after path) step
    (by rw [post.call.1]; decide)
  exact ⟨s, u, t, built, run, converted, copy, entry, (text.after path).after step⟩

/-- The dispatch enters OP_HASH160 at the measured address with its
actual return link, script index, opcode index and charged count. -/
theorem Paired.entry (run : Paired m i sig h signature key w) :
    w.pc = btcdRV64OpcodeHash160Base ∧ w.regs 1 = btcdRV64DispatchOpcodeBase + 2710 ∧
    readLE w.mem (EngineWitness.window 0 + 152) 8 = 1 ∧
    readLE w.mem (EngineWitness.window 0 + 160) 8 = 1 ∧
    readLE w.mem (EngineWitness.window 0 + 376) 8 = 2 := by
  obtain ⟨_, _, _, _, ⟨_, _, post⟩, _⟩ := run
  exact ⟨post.call.1, post.call.2.1, post.fields.1, post.opcode, post.charged⟩

/-- For every installed digest caller the paired run reaches the
linked handler before any hash service is used. -/
theorem run (valid : i < count) (fit : count ≤ 2 ^ 21)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20)
    (ok : Segment.Installed m
      (EngineWitness.DigestLayout.parts i count sig (Script.payToPubKeyHashScript h))) :
    ∃ w, Paired m i sig h signature key w := by
  obtain ⟨s, built⟩ := construct valid fit unlock size ok
  obtain ⟨u, t, w, checked⟩ := built.dispatch valid fit unlock size ok
  exact ⟨w, checked.paired built valid fit unlock size ok⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.Dispatched.paired
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.Paired.entry
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.run

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
