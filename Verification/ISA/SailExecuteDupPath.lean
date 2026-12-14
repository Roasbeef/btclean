import SailExecuteSplitPath
import SailExecuteDupRAM

/-!
  # Paired RV64 client returns for an unlocking push and OP_DUP

  Use the same returned constructor state for Execute. Every client
  segment, including both stack helpers, retires in Sail. Allocations
  and conversions use the original deterministic Go responses.

  Checked claims:
  * The locking Step starts with the original slot at depth one.
  * The second Step runs OP_DUP and the linked Boolean test reads
    the duplicate before the checked return.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.DupFixture

open BtcLean.Impl.Btcd.RiscV
open EngineWitness (old live respond returnedPtrs)
open EngineWitness.Split (regs)
open EngineWitness.Dup (memory)
open PushFixture (ram ordinary)
open Spend (PushSequence)
open BtcLean.Impl.ISA.Tokenizer (word)
open Execute (invoke SplitPushReturn)

set_option maxRecDepth 65536

variable {i count : Nat} {sig : List UInt8} {first : Script.Token}

/-- The paired constructor produces the very engine and caller state
used in the paired Execute run through the final return. -/
def PairedRun (i count : Nat) (sig : List UInt8) (verdict : Bool) : Prop :=
  let m := memory i count sig
  let r := regs i [118]
  let vm := EngineWitness.window 0
  let pair := EngineWitness.window 1
  let main := EngineWitness.window 2
  let alt := EngineWitness.window 3
  ∃ s,
    NewEngine.Returned ram live respond old vm pair main alt
      r m 0xc000 (word sig.length) (word sig.length) s ∧
    PairedConstructor ram live respond old vm pair main alt m r s ∧
    SplitPushReturn (withinImages ram DupImages) live respond m old vm
      0x5000 (r 27) (invoke s 0x5000) verdict ∧
    SplitFixture.PairedWith DupImages m vm 0x5000 (r 27) (invoke s 0x5000) verdict

/-- A selected unlocking push followed by the locking byte OP_DUP
reaches both paired public returns with the truth of the original item. -/
theorem run (valid : i < count) (fit : count ≤ 2 ^ 21)
    (unlock : PushSequence sig [first]) (small : sig.length ≤ 10000) :
    PairedRun i count sig (Script.castToBool first.data) := by
  let e := entry valid fit small
  obtain ⟨base, helper, extra, space, deeper⟩ := machine valid fit unlock small
  obtain ⟨_, env, zero, stack, runtime, apart, free, parser, src, ctx, length, support,
    allocations, tx, even, images, code, dispatch, table, drop, checks, link, ready⟩ := base
  have nz : word sig.length ≠ 0 := by
    intro eq
    have len := congrArg BitVec.toNat eq
    have pos := (unlock.nil_iff.not.mpr (by simp))
    simp [word] at len
    have := List.length_pos_iff.mpr pos
    omega
  have off (mask : Word) : ((regs i [118] 15).truncate 32).zeroExtend 64 &&& mask = 0 := by
    rw [zero]
    simp
  have room : (readLE (memory i count sig) (regs i [118] 27 + 16) 8).toNat <
      (old + 128).toNat := by
    rw [EngineWitness.Dup.guard (EngineWitness.Dup.ordered valid fit small)]
    decide
  obtain ⟨vm, pair, main, alt, s, ret⟩ :=
    NewEngine.returns_unlessHash (sig := sig) (execute_setup env) e (.inl nz)
      (off 32) (off 1024) (.inl (off 1)) stack src.access.guard room
      (execute_objects runtime) (fun _ _ _ via => apart _ _ _ (execute_pair via)) free
      (execute_parser parser) (execute_input src) (execute_input ctx) length small (by decide)
      (execute_stacks support) (execute_allocations allocations) (off 256) (off 4096) tx even
  obtain ⟨rfl, rfl, rfl, rfl⟩ := returnedPtrs ret
  have broad := execute_returned ret
  obtain ⟨away, frame, array, responses⟩ := ready _ _ _ _ s broad
  have built := paired_newEngine ret ordinary
    (execute_safe env support parser images code dispatch (fun _ _ keep _ => keep))
    (execute_loaded env support parser images code dispatch (fun _ _ _ _ => rfl))
  obtain ⟨drop', helper'⟩ := dup_access drop helper
  have path := Execute.executeDup (dup_extends.returned ret)
    (dup_extends.setup env) (dup_extends.images images) (dup_extends.parser parser)
    (dup_extends.input src) (dup_extends.input ctx)
    ⟨code.1, dup_extends.member .opcode code.2.1, code.2.2⟩
    ⟨dispatch.1, dup_extends.member .dispatch dispatch.2.1, dispatch.2.2⟩
    helper' extra space (narrow (deeper _ _ _ _ s broad)) table stack free (by
      intro vm pair t run
      obtain ⟨rfl, rfl⟩ := EngineWitness.pairPtrs run
      exact ⟨EngineWitness.clear (by decide) (by decide),
        EngineWitness.clear (by decide) (by decide)⟩)
    away (dup_extends.dispatch frame) array drop' (dup_checks checks)
    (off 32) link length unlock small (SplitFixture.callsFor dup_extends responses)
  refine ⟨s, broad, built, path, ?_⟩
  obtain ⟨_, _, _, _, success⟩ := broad
  have kept := (Execute.returnedFrame success).kept
  have text := return_text env support parser images code dispatch drop checks kept
  obtain ⟨loaded, safe⟩ := dup_loaded text helper kept
  exact SplitFixture.paired_with dup_extends dup_gap loaded safe path

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.DupFixture.run

end BtcLean.Impl.ISA.RV64.SailCheck.DupFixture
