import BtcLean.Impl.ISA.RV64.EvalBothZeroPushed
import BtcLean.Impl.ISA.RV64.VerifyInitialUnlock
import BtcLean.Impl.ISA.Spend.ZeroKeyPair

/-!
  # Returning an empty public key to the RV64 verifier

  The first linked interpreter receives the caller's exact script
  bytes. Each zero-length vector occupies one slot in the returned
  array, independently of the original encoding.

  Checked claims:
  * The caller receives two items and the original consensus flags.
  * The header and payload observations agree with the base evaluator.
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
open Core.SequencePool (headers)
open Eval.Payload.Initial (WithZeroKey zeroKeyItems)
variable {signature : Script.Token}

/-- The original verifier calls the unlocking interpreter and regains
its protected inputs and the signature followed by the empty key. -/
structure ZeroKeyUnlocked (flags : Flags) (sig pk : List UInt8) (signature : Script.Token)
    (t : State) : Prop where
  /-- The entry fills, reader and actual linked return compose on one state. -/
  path : ∃ s back before, Memset.Via permissions fill respond [sp + 217, sp + 258]
      ⟨coreRV64VerifyScriptBase, registers flags, memory sig pk⟩ s ∧
    EvalCall coreRV64VerifyScriptBase sp 0x6028 (registers flags) 224 (regs 10) 216 s ∧
    WithZeroKey live (child sp) signature.data s back ∧
    CheckedTrace permissions back before ∧ (∃ width, fetch before = some (.jalr 0 1 0, width)) ∧
    CheckedStep permissions before t
  /-- The independent base interpreter leaves an empty key above the signature. -/
  eval : ∀ checker, Script.eval flags .base checker 0 sig [] = .ok [[], signature.data]
  /-- All original verifier arguments survive the call. -/
  frame : UnlockFrame live 0 sp low 0x6028 0xc0ffee (registers flags) (memory sig pk) t
  /-- The two live headers contain the exact signature and a null vector. -/
  stack : ItemStack permissions live t.mem sp (headers 2) 2 (zeroKeyItems signature.data)

/-- With either a null or allocated signature, the first interpreter
call returns to the verifier with every original input still live. -/
theorem unlockZeroKey (flags : Flags) (seq : Spend.ZeroKeyPush sig signature op)
    (small : pk.length ≤ 10000) :
    ∃ t, ZeroKeyUnlocked flags sig pk signature t := by
  obtain ⟨firstOp, tail, rfl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos seq.nonempty)
  have size := seq.length.trans (by decide : 530 ≤ 3840)
  let r := registers flags
  have obj := loaded (sig := firstOp :: tail) small
  have env := environment (sig := firstOp :: tail) small
  have heap := resources flags (firstOp :: tail) small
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
    Eval.Payload.Initial.returns_withZeroKey bounded setup seq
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
    by simp [zeroKeyItems], fits, header, slots, backed, entries⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
