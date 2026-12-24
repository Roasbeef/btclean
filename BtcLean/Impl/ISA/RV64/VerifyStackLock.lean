import BtcLean.Impl.ISA.RV64.VerifyStackCopied
import BtcLean.Impl.ISA.RV64.VerifyBackupLock

/-!
  # The locking call after any legal push sequence

  VerifyScript fills two buffers and calls the interpreter again with the
  locking script. The unlocking script may have left any number of items.
  With P2SH on, the verifier also holds the saved copy of all of them.

  Checked claims:
  * Every flag word reaches the locking call with the original stack.
  * The saved copy exists exactly when the P2SH flag is set.
  * No item count is fixed. P2PK leaves one item and P2PKH leaves two.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.StackBackup

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open VerifyWitness (sp low fill)
open VerifySequencePool (permissions respond)
open VerifySequenceFixture (live kept frames)
open Flagged (Unlocked registers fillContext resources masks)
open StackItems
open BtcLean.Script (Flags)
open Verify

set_option maxRecDepth 65536

variable {s t : State} {m heap : Memory} {sig pk : List UInt8} {flags : Flags}
  {tokens : List Script.Token} {array : Word} {capacity : Nat} {items : Items}

/-- The route through the two fills includes the stack copy if and only if
the P2SH flag is set. -/
def ViaLock (flags : Flags) (items : Items) (s t : State) : Prop :=
  if flags.p2sh then
    ∃ u, ViaCopy items s u ∧ Memset.Via permissions fill respond [sp + 345, sp + 386] u t
  else Memset.Via permissions fill respond [sp + 345, sp + 386] s t

/-- The verifier's second vector: an owned copy with P2SH, else empty. -/
def SavedCopy (flags : Flags) (m : Memory) (items : Items) : Prop :=
  if flags.p2sh then SavedStack m items else EmptyCopy m sp

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The state at the call that runs the locking script, with its checked
path from the entry of VerifyScript. -/
structure AtLock (flags : Flags) (sig pk : List UInt8) (tokens : List Script.Token)
    (array : Word) (capacity : Nat) (items : Items) (t : State) : Prop where
  /-- The unlocking call returned this stack and the verifier then took the
  branch that the flag selects. -/
  path : ∃ s, Unlocked flags sig pk tokens array capacity items s ∧ ViaLock flags items s t
  /-- The interpreter's arguments include the original consensus word. -/
  call : EvalCall coreRV64VerifyScriptBase sp 0x6028 (registers flags) 328
    (registers flags 11) 344 t
  /-- The verifier still holds the selected witness pointer. -/
  witness : t.regs 18 = selectedWitness coreRV64VerifyScriptBase (registers flags 12)
  /-- The spilled bit is from the original argument. -/
  bit : readLE t.mem (sp + 8) 8 = registers flags 13 &&& 1
  /-- The main stack retains all items and their allocation rights. -/
  stack : MainStack permissions live t.mem sp array capacity items
  /-- The saved stack has the correct contents for this flag. -/
  backup : SavedCopy flags t.mem items
  /-- The verifier can recover its link, guard and original registers. -/
  saved : Saved t.mem sp 0xc0ffee (registers flags)
  /-- Both branches preserve the protected caller inputs. -/
  keep : ∀ a k, Protected live sp low (registers flags 15) a k →
    readLE t.mem a k = readLE (memory sig pk) a k

/-- The two fills after the copy lead to the call for the locking script. -/
theorem Copied.fills (h : Copied flags sig pk array capacity items s) (small : pk.length ≤ 10000) :
    ∃ t, Memset.Via permissions fill respond [sp + 345, sp + 386] s t ∧
      EvalCall coreRV64VerifyScriptBase sp 0x6028 (registers flags) 328
        (registers flags 11) 344 t ∧
      t.regs 18 = selectedWitness coreRV64VerifyScriptBase (registers flags 12) ∧
      readLE t.mem (sp + 8) 8 = 1 ∧ Written (registers flags) sp 0xc0ffee s.mem t.mem := by
  have ctx := fillContext (flags := flags) small h.keep
  have gap : DisjointRead sp 600 (0 + coreRV64VerifyScriptBase) part.size :=
    shorter (ctx.safe.1) (by decide)
  obtain ⟨u, path, req, main, w1, b1, prior, words, saved⟩ :=
    requestPk ctx.text gap ctx.write ctx.words h.args h.saved h.main ctx.exec
  have start : CheckedTrace permissions s u := by
    have pc : s.pc = 0 + coreRV64VerifyScriptBase + 254 := h.pc
    rw [← pc] at path
    exact path
  obtain ⟨t, tail, next, w2, b2, post, header, regs⟩ :=
    preparePkKeeping (ctx.after prior) VerifySequencePool.fills req main saved
  exact ⟨t, Memset.Via.prepend start tail, next, w2.trans (w1.trans h.witness),
    b2.trans (b1.trans h.bit), prior.trans post, words.trans header, regs⟩

/-- After any legal push sequence, the verifier reaches the locking call
under every flag word. -/
theorem lock (h : Unlocked flags sig pk tokens array capacity items s)
    (seq : Spend.PushSequence sig tokens) (limit : tokens.length ≤ 1000)
    (small : pk.length ≤ 10000) :
    ∃ t, AtLock flags sig pk tokens array capacity items t := by
  have inputs := resources flags sig small
  have frame := inputs.frame.1.mono inputs.subset
  have status := fun nz => (inputs.reserved.status nz).1
  have bit := (masks flags).2.2.2.2.1
  by_cases enabled : flags.p2sh = true
  · rw [ite_eq_left enabled] at bit
    obtain ⟨u, run, ready⟩ := copied h seq limit small bit
    obtain ⟨t, tail, call, witness, flag, change⟩ := ready.fills small
    refine ⟨t, ⟨s, h, ?_⟩, call, witness, flag.trans bit.symm,
      ready.stack.written change frame inputs.reserved.frame status,
      ?_, change.2.2, fun a k safe => (change.1 _ _ safe.2.2).trans (ready.keep a k safe)⟩
    · rw [ViaLock, ite_eq_left enabled]
      exact ⟨u, run, tail⟩
    · rw [SavedCopy, ite_eq_left enabled]
      exact ready.copy.written change
  rw [ite_eq_right enabled] at bit
  obtain ⟨pc, yes, main, witness, args, empty, saved, keep⟩ := h.frame
  have ctx := fillContext (flags := flags) small keep
  obtain ⟨t, path, call, selected, flag, change⟩ :=
    passStack ctx VerifySequencePool.fills pc yes main args saved bit
  refine ⟨t, ⟨s, h, ?_⟩, call, selected.trans witness, flag,
    h.stack.written change frame inputs.reserved.frame status,
    ?_, change.2.2, fun a k safe => (change.1 _ _ safe.2.2).trans (keep a k safe)⟩
  · rw [ViaLock, ite_eq_right enabled]
    exact path
  · rw [SavedCopy, ite_eq_right enabled]
    have words := change.2.1
    unfold Keeps at words
    simpa (disch := decide) only [EmptyCopy, words] using empty

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.StackBackup
