import BtcLean.Impl.ISA.RV64.VerifyInitialSetup
import BtcLean.Impl.ISA.RV64.VerifyInitialStack
import BtcLean.Impl.ISA.RV64.VerifyUnlockFlagSetup

/-!
  # The empty-signature return to the RV64 verifier

  Checked claims:
  * OP_0 followed by any bounded nonempty key succeeds in the first interpreter.
  * The next decision sees the two occupied headers and the original consensus word.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open Verify
open VerifyWitness (sp low fill away)
open VerifySequencePool (permissions respond)
open VerifySequenceFixture (regs live frames kept bounded)
open BtcLean.Script (Flags)

set_option maxRecDepth 65536

variable {sig pk : List UInt8} {flags : Flags} {r : Nat → Word} {s t : State}
variable [supplied : Core.CallerMemory (BitVec 64)]
  {op : UInt8} {tail : List UInt8}
open Core.SequencePool (headers payload)
open Eval.Payload.Initial (KeyPath)
variable {key : Script.Token}

/-- The checked first return delivers the empty signature followed
by the original key, with the consensus flags and witness still live. -/
structure NullUnlocked (flags : Flags) (sig pk : List UInt8) (key : Script.Token)
    (t : State) : Prop where
  /-- The entry fills, reader and actual linked return compose on one state. -/
  path : ∃ s back before, Memset.Via permissions fill respond [sp + 217, sp + 258]
      ⟨coreRV64VerifyScriptBase, registers flags, memory sig pk⟩ s ∧
    EvalCall coreRV64VerifyScriptBase sp 0x6028 (registers flags) 224 (regs 10) 216 s ∧
    KeyPath live (child sp) key.data s back ∧
    CheckedTrace permissions back before ∧ (∃ width, fetch before = some (.jalr 0 1 0, width)) ∧
    CheckedStep permissions before t
  /-- The independent base interpreter leaves the key above the empty signature. -/
  eval : ∀ checker, Script.eval flags .base checker 0 sig [] = .ok [key.data, []]
  /-- All original verifier arguments survive the call. -/
  frame : UnlockFrame live 0 sp low 0x6028 0xc0ffee (registers flags) (memory sig pk) t
  /-- The two live headers contain a null vector and the allocated key. -/
  stack : ItemStack permissions live t.mem sp (headers 2) 2 [(0, []), (payload 1, key.data)]

/-- The unlocking EvalScript call returns to VerifyScript with the
original key and a null signature under every consensus flag word. -/
theorem unlockEmpty (flags : Flags) (seq : Spend.EmptySignaturePush sig key)
    (small : pk.length ≤ 10000) :
    ∃ t, NullUnlocked flags sig pk key t := by
  obtain ⟨op, tail, rfl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos seq.nonempty)
  have size := seq.length.trans (by decide : 526 ≤ 3840)
  let r := registers flags
  have obj := loaded (sig := op :: tail) small
  have env := environment (sig := op :: tail) small
  have heap := resources flags (op :: tail) small
  have space : child sp = low + 144 := rfl
  obtain ⟨_, off, minimal, _⟩ := masks flags
  obtain ⟨_, sigRead, sigSpan⟩ := sigRangeInPage size
  obtain ⟨s, path, call, chosen, intact⟩ := reachSigWithWitness (r := r)
    obj frames env VerifySequencePool.fills (ready small) rfl off
  have fields : Fields sp (r 15) s.regs :=
    ⟨.inl call.2.2.2.2.2.2.2.1, call.2.2.2.2.2.2.2.2.1⟩
  have setup := setupReadsAt (r := r) obj frames env minimal (unlockingInPage small size)
    space (away (by decide)) sigRead (kept (by decide)) sigSpan (kept (by decide +kernel))
    (kept (by decide +kernel)) heap (tables small) (fun _ _ => library small _)
    seq.readAll (size.trans (by decide)) call (by decide) fields intact
  have target := call.1
  rw [eval_location] at target
  change s.pc = coreRV64EvalScriptBase at target
  have first : (⟨coreRV64EvalScriptBase, s.regs, s.mem⟩ : State) = s := by rw [← target]
  obtain ⟨back, run, before, t, trace, ret, step, post⟩ :=
    Eval.Payload.Initial.returns_emptySignature bounded setup seq
  rw [first] at run
  have effects : Eval.Numeric.Effects live s.regs low (child sp) s.mem t.mem := by
    intro a n span gap
    apply post.2.2.2.2.2.2 a n span
    rw [Eval.Numeric.readerBase space]
    exact gap.storeField 32 112 (by decide)
  have frame := unlockFrame (r := r) (t := t) (bias := 0) env heap.frame.1 space call chosen intact
    post.1 post.2.1 post.2.2.1 effects
  obtain ⟨_, _, _, fits, header, ⟨entries, backed, slots⟩, _⟩ := post
  rw [call.2.2.1] at header
  exact ⟨t, ⟨s, back, before, path, call, run, trace, ret, step⟩, seq.eval flags, frame,
    by simp, fits, header, slots, backed, entries⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
