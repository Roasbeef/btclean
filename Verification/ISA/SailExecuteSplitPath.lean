import SailExecuteSplitConstructor
import SailExecuteSplitRAM
import SailExecuteSplitReturn

/-!
  # The paired constructor and both executions of RV64 Step

  The constructor receives both original scripts. Reuse its actual
  engine, two headers and stack arrays at Execute entry. The first
  DropN preserves both script headers for the script switch. The
  second keeps the two occupied slots for the final test.

  Checked claims:
  * The constructor retires in Sail around its four modeled allocations.
  * Execute switches to the second script with one inherited item.
  * The paired public return has the truth of the locking item.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.SplitFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open EngineWitness (old live respond prior returnedPtrs)
open EngineWitness.Split (memory regs)
open PushFixture (ram ordinary)
open Spend (PushSequence)
open BtcLean.Impl.ISA.Tokenizer (word)
open Execute (invoke SplitPushCalls SplitPushReturn)

set_option maxRecDepth 65536

variable {i count : Nat} {sig pk : List UInt8} {first second : Script.Token}

/-- Restricting fetches to a larger certified family transfers all
conversion responses along the reached script-switch path. -/
theorem callsFor {family : Word → Array (BitVec 8) → Prop} (sub : ExecSubset family)
    {m : Memory} {vm pair main ra g : Word} {s : State}
    (h : SplitPushCalls ram live respond m old vm pair main ra g s) :
    SplitPushCalls (withinImages ram family) live respond m old vm pair main ra g s := by
  obtain ⟨during, regions, headers, service, next⟩ := h
  refine ⟨during, regions, headers, sub.runtime service, ?_⟩
  intro u via pc index depth
  obtain ⟨keep, slot, both, copy, reject⟩ :=
    next u (sub.viaConversion via) pc index depth
  refine ⟨keep, slot, both, sub.runtime copy, ?_⟩
  intro before t run saved kept result
  obtain ⟨last, safe, handler⟩ :=
    reject before t (sub.viaConversion run) saved kept result
  exact ⟨last, safe, sub.runtime handler⟩

/-- The concrete linked constructor and Execute share the same engine
and return link. Every client segment is paired with Sail, including
the script switch and both public returns. -/
def PairedRun (i count : Nat) (sig pk : List UInt8) (verdict : Bool) : Prop :=
  let m := memory i count sig pk
  let r := regs i pk
  let vm := EngineWitness.window 0
  let pair := EngineWitness.window 1
  let main := EngineWitness.window 2
  let alt := EngineWitness.window 3
  ∃ s,
    NewEngine.Returned ram live respond old vm pair main alt
      r m 0xc000 (word sig.length) (word sig.length) s ∧
    PairedConstructor ram live respond old vm pair main alt m r s ∧
    SplitPushReturn (withinImages ram ReturnImages) live respond m old vm
      0x5000 (r 27) (invoke s 0x5000) verdict ∧
    PairedReturn m vm 0x5000 (r 27) (invoke s 0x5000) verdict

/-- With one legal push per script, the ordinary-RAM caller runs both
linked public methods. Their actual client instructions retire in Sail
and the final nil test observes the locking payload. -/
theorem run (valid : i < count) (fit : count ≤ 2 ^ 21)
    (unlock : PushSequence sig [first]) (lock : PushSequence pk [second])
    (sigSmall : sig.length ≤ 10000) (pkSmall : pk.length ≤ 10000) :
    PairedRun i count sig pk (Script.castToBool second.data) := by
  let e := entry valid fit sigSmall pkSmall
  obtain ⟨_, env, zero, stack, runtime, apart, free, parser, src, ctx, length, support,
    allocations, tx, even, images, code, dispatch, table, drop, checks, link, ready⟩ :=
    machine valid fit unlock lock sigSmall pkSmall
  have nz : word sig.length ≠ 0 := by
    intro eq
    have len := congrArg BitVec.toNat eq
    have pos := (unlock.nil_iff.not.mpr (by simp))
    simp [word] at len
    have := List.length_pos_iff.mpr pos
    omega
  have off (mask : Word) : ((regs i pk 15).truncate 32).zeroExtend 64 &&& mask = 0 := by
    rw [zero]
    simp
  have room : (readLE (memory i count sig pk) (regs i pk 27 + 16) 8).toNat <
      (old + 128).toNat := by
    rw [EngineWitness.Split.guard (EngineWitness.Split.ordered valid fit sigSmall pkSmall)]
    decide
  obtain ⟨vm, pair, main, alt, s, ret⟩ :=
    NewEngine.returns_unlessHash (sig := sig) (execute_setup env) e (.inl nz)
      (off 32) (off 1024) (.inl (off 1)) stack src.access.guard room
      (execute_objects runtime) (fun _ _ _ via => apart _ _ _ (execute_pair via)) free
      (execute_parser parser) (execute_input src) (execute_input ctx) length sigSmall pkSmall
      (execute_stacks support) (execute_allocations allocations) (off 256) (off 4096) tx even
  obtain ⟨rfl, rfl, rfl, rfl⟩ := returnedPtrs ret
  have broad := execute_returned ret
  obtain ⟨away, frame, array, responses⟩ := ready _ _ _ _ s broad
  have built := paired_newEngine ret ordinary
    (execute_safe env support parser images code dispatch (fun _ _ keep _ => keep))
    (execute_loaded env support parser images code dispatch (fun _ _ _ _ => rfl))
  have path := Execute.executeSplitPush (return_extends.returned ret)
    (return_extends.setup env) (return_extends.images images) (return_extends.parser parser)
    (return_extends.input src) (return_extends.input ctx)
    ⟨code.1, return_extends.member .opcode code.2.1, code.2.2⟩
    ⟨dispatch.1, return_extends.member .dispatch dispatch.2.1, dispatch.2.2⟩
    table stack free (by
      intro vm pair t run
      obtain ⟨rfl, rfl⟩ := EngineWitness.pairPtrs run
      exact ⟨EngineWitness.clear (by decide) (by decide),
        EngineWitness.clear (by decide) (by decide)⟩)
    away (return_extends.dispatch frame) array (return_drop drop) (return_checks checks)
    (off 32) link length unlock lock sigSmall pkSmall (callsFor return_extends responses)
  refine ⟨s, broad, built, path, ?_⟩
  obtain ⟨_, _, _, _, success⟩ := broad
  have text := return_text env support parser images code dispatch drop checks
    (Execute.returnedFrame success).kept
  exact paired_return text.1
    (text.2 (prior 5) (fun _ _ span _ => span.mono EngineWitness.dropLive.original)) path

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.SplitFixture.callsFor
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.SplitFixture.run

end BtcLean.Impl.ISA.RV64.SailCheck.SplitFixture
