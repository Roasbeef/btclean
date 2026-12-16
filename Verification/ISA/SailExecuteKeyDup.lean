import SailExecuteKeyConstructor

/-!
  # Switching the selected input to OP_DUP under certified fetches

  The 1003-element stack allocation supports the two scriptSig
  pushes and the duplicate key. The constructor, script switch and
  DUP instruction share their input and output states.

  Checked claims:
  * The two scriptSig pushes and the linked DUP helper leave the
    original signature, public key and its duplicate on the stack.
  * The VM counters, script pointers and constructor slots survive.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open EngineWitness (old live respond prior priorSpan)
open EngineWitness.Split (regs)
open PushFixture (ram ordinary below)
open Spend (PushSequence keyHashLength keyHashEncoding)
open EngineWitness (Segment)
open Execute (invoke PushReady PushItems PushItem PushControl ViaConversion)

set_option maxRecDepth 65536

variable {m : Memory} {i count : Nat} {sig pk h : List UInt8}
  {signature key : Script.Token} {s t u w : State}

/-- Every checked instruction fetch lies inside the constructor,
script-switch and DUP image family. -/
abbrev policy : Permissions := withinImages ram DupImages

/-- The helper uses readable ordinary RAM and the original scratch
allocation while fetches are restricted to the certified family. -/
theorem frame : Execute.DupFrame policy (Execute.dispatchBase old)
    (EngineWitness.window 0) (EngineWitness.window 2) 1003 := by
  apply DupFixture.narrow
  have h := EngineWitness.Dup.frame
  refine ⟨⟨h.link.1, below (by decide)⟩, h.write, h.clear, h.away, h.flag,
    EngineWitness.interval (by decide) ?_⟩
  intro x lo hi
  exact .inr ⟨le_trans (by decide) lo, hi.trans_le (by decide)⟩

/-- The caller resumes after conversion with both original pushes,
then reaches the next opcode with the same key on top twice. -/
def Duplicated (m : Memory) (sig pk : List UInt8) (signature key : Script.Token)
    (s u t : State) : Prop :=
  let vm := EngineWitness.window 0
  let main := EngineWitness.window 2
  ViaConversion policy (prior 5) respond (btcdRV64DropNBase + 82) 28 0x5b0457 46
      (invoke s 0x5000) u ∧
    PushReady live m old vm main 0x5000 0x6000 0x9000 1 pk 0 25 2 0 0 u ∧
    PushItems policy live m old main 0xc000 sig.length [signature, key] u.mem ∧
    CheckedTrace policy u t ∧
    PushReady live m old vm main 0x5000 0x6000 0x9000 1 pk 1 25 3 1 1 t ∧
    PushItem policy live m old main 0xc000 0 0 sig.length signature t.mem ∧
    PushItem policy live m old main 0xc000 1 signature.byteSize sig.length key t.mem ∧
    PushItem policy live m old main 0xc000 2 signature.byteSize sig.length key t.mem ∧
    PushControl vm s.mem t.mem ∧ Execute.Locked vm (EngineWitness.window 1) s.mem t.mem

/-- Starting at the paired constructor return, the checked caller
runs the selected scriptSig and duplicates the actual public key. -/
theorem Constructed.duplicate
    (built : Constructed m i sig (Script.payToPubKeyHashScript h) s)
    (valid : i < count) (fit : count ≤ 2 ^ 21)
    (unlock : PushSequence sig [signature, key]) (size : h.length = 20)
    (ok : Segment.Installed m
      (EngineWitness.DigestLayout.parts i count sig (Script.payToPubKeyHashScript h))) :
    ∃ u t, Duplicated m sig (Script.payToPubKeyHashScript h) signature key s u t := by
  let pk := Script.payToPubKeyHashScript h
  let r := regs i pk
  obtain ⟨_, env, zero, stack, _, _, free, parser, src, ctx, _, _, _, _, _,
    images, code, dispatch, table, drop, _, _, calls⟩ := machine valid fit unlock size ok
  obtain ⟨away, stackFrame, array, _⟩ := calls _ _ _ _ s (execute_returned built.1)
  obtain ⟨drop', helper'⟩ := dup_access drop (helper ok)
  have second : NewEngine.ParseInput ram live m old (r 27) (r 10) (r 12)
      (118 :: 169 :: 20 :: (h ++ [136, 172])) := by
    rw [← keyHashEncoding size]
    exact ctx
  have length : r 11 = word (118 :: 169 :: 20 :: (h ++ [136, 172])).length := by
    rw [← keyHashEncoding size]
    rfl
  have small := unlock.pairLength.trans (by decide : 1050 ≤ 10000)
  have bound := (keyHashLength size).le.trans (by decide : 25 ≤ 10000)
  have pos := List.length_pos_of_ne_nil (unlock.nil_iff.not.mpr (by simp))
  obtain ⟨u, via, ready, items, t, path, next, original, top, copy, control, keep⟩ :=
    Execute.executePairDupHolding (ra := 0x5000) (pk := 169 :: 20 :: (h ++ [136, 172]))
      (dup_extends.returned built.1) (dup_extends.setup env) (dup_extends.images images)
      (dup_extends.parser parser) (dup_extends.input src) (dup_extends.input second)
      ⟨code.1, dup_extends.member .opcode code.2.1, code.2.2⟩
      ⟨dispatch.1, dup_extends.member .dispatch dispatch.2.1, dispatch.2.2⟩
      helper' (fun _ _ => EngineWitness.outside (by decide) (by decide))
      (by rw [EngineWitness.DigestLayout.guardIn ok]; decide)
      frame table stack free (by
        intro vm pair v run
        obtain ⟨rfl, rfl⟩ := EngineWitness.pairPtrs run
        exact ⟨EngineWitness.clear (by decide) (by decide),
          EngineWitness.clear (by decide) (by decide)⟩)
      away (dup_extends.dispatch stackFrame) array drop' EngineWitness.dropLive
      (priorSpan (by decide)) (priorSpan (by decide))
      (dup_extends.runtime (PushFixture.conversion _)) (by rw [zero]; simp) pos small
      unlock (by simp) length (by rw [← keyHashEncoding size]; exact bound)
  have cap : (regs i (Script.payToPubKeyHashScript h) 12).toNat = 25 := by
    change (word (Script.payToPubKeyHashScript h).length).toNat = 25
    rw [keyHashLength size]
    decide
  have bytes : (word sig.length).toNat = sig.length := by simp [word]; omega
  rw [← keyHashEncoding size, cap] at ready next
  rw [bytes] at items original top copy
  exact ⟨u, t, via, ready, items, path, next, original, top, copy,
    control, keep (EngineWitness.separate (by decide) (by decide) (by decide))⟩

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.frame
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.Constructed.duplicate

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
