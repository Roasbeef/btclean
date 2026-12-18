import BtcLean.Impl.ISA.RV64.VerifyUnlockFlagSetup

/-!
  # The RV64 unlocking result with the original consensus word

  The P2SH selector is still live on the first interpreter return.
  Both branches use the same checked stack and saved registers.

  Checked claims:
  * The linked first return and independent stack agree on every bounded push sequence.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open Tokenizer (word)
open Verify
open VerifyWitness (sp low fill away)
open VerifySequencePool (permissions respond)
open VerifySequenceFixture (regs live frames range kept bounded parts)
open EngineWitness (Segment)
open BtcLean.Script (Flags)

set_option maxRecDepth 65536

variable {sig pk : List UInt8} {flags : Flags} {m : Memory} {empty : Bool}
  {r : Nat → Word} {s t u v : State} {tokens : List Script.Token}

open Core.StackItems (Items)

variable [supplied : Core.CallerMemory (BitVec 64)]
  {op : UInt8} {tail : List UInt8}

/-- The checked entry, first EvalScript call, actual return,
retained stack ownership and verifier frame for the original
consensus flag register. -/
structure Unlocked (flags : Flags) (sig pk : List UInt8) (tokens : List Script.Token)
    (array : Word) (capacity : Nat) (items : Items) (t : State) : Prop where
  /-- The first return follows both zero fills and all measured stack operations. -/
  path : ∃ s, Memset.Via permissions fill respond [sp + 217, sp + 258]
      ⟨coreRV64VerifyScriptBase, registers flags, memory sig pk⟩ s ∧
    EvalCall coreRV64VerifyScriptBase sp 0x6028 (registers flags) 224 (regs 10) 216 s ∧
    SequencePushed permissions live respond 0 0x5300 sp array capacity items tokens s t
  /-- The stack has the original payloads in program order. -/
  order : items.map Prod.snd = tokens.map Script.Token.data
  /-- The first Script result agrees with the independent interpreter. -/
  eval : ∀ checker, Script.eval flags .base checker 0 sig [] = .ok (items.map Prod.snd).reverse
  /-- The caller retains its arguments, witness and protected fields. -/
  frame : UnlockFrame live 0 sp low 0x6028 0xc0ffee (registers flags) (memory sig pk) t
  /-- The returned verifier owns the complete allocated main stack. -/
  stack : MainStack permissions live t.mem sp array capacity items

/-- Every nonempty push sequence fitting on the scriptSig page
and within the stack limit reaches the first EvalScript return
under every consensus word, before the P2SH copy decision. -/
theorem unlock (flags : Flags) (seq : Spend.PushSequence (op :: tail) tokens)
    (size : (op :: tail).length ≤ 3840) (limit : tokens.length ≤ 1000)
    (small : pk.length ≤ 10000) :
    ∃ array capacity items t, Unlocked flags (op :: tail) pk tokens array capacity items t := by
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
  have setup := setupSequenceAt (r := r) obj frames env minimal (unlockingInPage small size)
    space (away (by decide)) sigRead (kept (by decide)) sigSpan (kept (by decide +kernel))
    (kept (by decide +kernel)) heap (tables small) (fun _ _ => library small _)
    seq (size.trans (by decide)) call (by decide) fields intact
  have target := call.1
  rw [eval_location] at target
  have first : (⟨0 + coreRV64EvalScriptBase, s.regs, s.mem⟩ : State) = s := by rw [← target]
  obtain ⟨array, capacity, items, back, run, order, before, t, trace, ret, step, post⟩ :=
    Eval.Payload.returns_sequence setup seq limit (response := respond)
      (by rw [first]; exact VerifySequencePool.runtime bounded _ _ seq (by omega))
  rw [first] at run
  have view := sequenceStackAt seq order call.2.2.1 post
  have effects : Eval.Numeric.Effects live s.regs low (child sp) s.mem t.mem := by
    intro a n span gap
    apply post.2.2.2.2.2.2 a n span
    rw [Eval.Numeric.readerBase space]
    exact gap.storeField 32 112 (by decide)
  have frame := unlockFrame (r := r) (t := t) (bias := 0) env heap.frame.1 space call chosen intact
    post.1 post.2.1 post.2.2.1 effects
  refine ⟨array, capacity, items, t, ⟨s, path, call,
    ⟨⟨back, before, run, trace, ret, step⟩, order, post⟩⟩, order, ?_, frame, view⟩
  intro checker
  rw [order]
  exact Spend.eval_pushSequence flags checker seq (size.trans (by decide)) limit

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
