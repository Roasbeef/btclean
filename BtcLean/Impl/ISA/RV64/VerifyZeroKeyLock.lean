import BtcLean.Impl.ISA.RV64.VerifyZeroKeyFills
import BtcLean.Impl.ISA.RV64.VerifyNullLock

/-!
  # Calling the RV64 locking interpreter with an empty key

  The P2SH selector determines whether the verifier needs the saved
  pair. Both branches supply the signature and the empty key to the
  same second interpreter call.

  Checked claims:
  * The locking call receives the original arguments and witness.
  * The original two items reach it in the same order on both branches.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Core
open VerifyWitness (sp)
open VerifySequencePool (permissions respond)

set_option maxRecDepth 65536

open BtcLean.Impl.ISA.TokenizerImages
open Verify
variable {m : Memory} {s t : State} {a : Word} {n : Nat}
open VerifySequenceFixture (live)
open VerifyWitness (low fill)
open SequencePool (headers)
open BtcLean.Script (Flags)
variable {sig pk : List UInt8} {flags : Flags} {signature : Script.Token} {op : UInt8}
open Eval.Payload.Initial (zeroKeyItems)
open VerifySequencePool (fills)

/-- The route through the two fills includes a complete backup if
and only if the original P2SH selector was set. -/
def ViaZeroKeyLock (flags : Flags) (xs : List UInt8) (s t : State) : Prop :=
  if flags.p2sh then
    ∃ u, ViaZeroKeyBackup xs s u ∧
      Memset.Via permissions fill respond [sp + 345, sp + 386] u t
  else Memset.Via permissions fill respond [sp + 345, sp + 386] s t

/-- A set selector requires an owned copy. With the selector
clear all three saved vector pointers are null. -/
def SavedZeroKey (flags : Flags) (m : Memory) (right : List UInt8) : Prop :=
  if flags.p2sh then ZeroKeyBackup m right else EmptyCopy m sp

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The actual state of the verifier at the locking call and its
checked path from the entry with both scripts loaded. -/
structure ZeroKeyLockCall (flags : Flags) (sig pk : List UInt8) (signature : Script.Token)
    (t : State) : Prop where
  /-- The unlocking call returns the exact two inputs used by the continuation. -/
  path : ∃ s, ZeroKeyUnlocked flags sig pk signature s ∧
    ViaZeroKeyLock flags signature.data s t
  /-- The actual interpreter arguments include the original consensus word. -/
  call : EvalCall coreRV64VerifyScriptBase sp 0x6028 (registers flags) 328
    (registers flags 11) 344 t
  /-- The verifier still holds the selected witness pointer. -/
  witness : t.regs 18 = selectedWitness coreRV64VerifyScriptBase (registers flags 12)
  /-- The spilled bit is from the original argument. -/
  bit : readLE t.mem (sp + 8) 8 = registers flags 13 &&& 1
  /-- The main stack retains its two items and their allocation rights. -/
  stack : ItemStack permissions live t.mem sp (headers 2) 2
    (zeroKeyItems signature.data)
  /-- The saved stack has the correct contents for this selector. -/
  backup : SavedZeroKey flags t.mem signature.data
  /-- The verifier can recover its link, guard and original registers. -/
  saved : Saved t.mem sp 0xc0ffee (registers flags)
  /-- Both paths preserve the protected caller inputs. -/
  keep : ∀ a k, Protected live sp low (registers flags 15) a k →
    readLE t.mem a k = readLE (memory sig pk) a k

/-- The actual two-push return reaches the locking interpreter for
every flag word, following precisely the branch selected by P2SH. -/
theorem ZeroKeyUnlocked.lock (h : ZeroKeyUnlocked flags sig pk signature s)
    (seq : Spend.ZeroKeyPush sig signature op) (small : pk.length ≤ 10000) :
    ∃ t, ZeroKeyLockCall flags sig pk signature t := by
  have inputs := resources flags sig small
  have frame := inputs.frame.1.mono inputs.subset
  have status := fun nz => (inputs.reserved.status nz).1
  have bit := (masks flags).2.2.2.2.1
  by_cases enabled : flags.p2sh = true
  · rw [ite_eq_left enabled] at bit
    obtain ⟨u, copied, ready⟩ :=
      h.copied (Spend.ZeroKeyPush.pair_iff.mp seq).2.2.2.1 small bit
    obtain ⟨t, run, call, witness, flag, change⟩ := ready.fills small
    refine ⟨t, ⟨s, h, ?_⟩, call, witness, flag.trans bit.symm,
      ready.stack.written change frame inputs.reserved.frame status,
      ?_, change.2.2, fun a k safe => (change.1 _ _ safe.2.2).trans (ready.keep a k safe)⟩
    · rw [ViaZeroKeyLock, ite_eq_left enabled]
      exact ⟨u, copied, run⟩
    · rw [SavedZeroKey, ite_eq_left enabled]
      exact ready.copy.written change
  rw [ite_eq_right enabled] at bit
  obtain ⟨pc, yes, main, witness, args, empty, saved, keep⟩ := h.frame
  have ctx := fillContext (flags := flags) small keep
  obtain ⟨t, path, call, selected, flag, change⟩ :=
    passStack ctx fills pc yes main args saved bit
  refine ⟨t, ⟨s, h, ?_⟩, call, selected.trans witness, flag,
    h.stack.written change frame inputs.reserved.frame status,
    ?_, change.2.2, fun a k safe => (change.1 _ _ safe.2.2).trans (keep a k safe)⟩
  · rw [ViaZeroKeyLock, ite_eq_right enabled]
    exact path
  · rw [SavedZeroKey, ite_eq_right enabled]
    have words := change.2.1
    unfold Keeps at words
    simpa (disch := decide) only [EmptyCopy, words] using empty

/-- Starting with the two scripts in caller memory, both P2SH selector
values reach the second interpreter with exactly the empty key. -/
theorem lockZeroKey (flags : Flags) (seq : Spend.ZeroKeyPush sig signature op)
    (small : pk.length ≤ 10000) :
    ∃ t, ZeroKeyLockCall flags sig pk signature t := by
  obtain ⟨_, run⟩ := unlockZeroKey flags seq small
  exact run.lock seq small

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
