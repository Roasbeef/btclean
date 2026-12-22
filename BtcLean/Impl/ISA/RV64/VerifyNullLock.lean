import BtcLean.Impl.ISA.RV64.VerifyNullFills
import BtcLean.Impl.ISA.RV64.VerifyBackupLock

/-!
  # The locking call after the RV64 empty signature

  Checked claims:
  * Both P2SH selector values preserve the original null signature and key.
  * Only the enabled branch creates the second independent key copy.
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
variable {sig pk : List UInt8} {flags : Flags} {key : Script.Token}
open SequencePool (payload)
open VerifySequencePool (fills)

/-- The route through the two fills includes a complete backup if
and only if the original P2SH selector was set. -/
def ViaNullLock (flags : Flags) (n : Nat) (s t : State) : Prop :=
  if flags.p2sh then
    ∃ u, ViaNullBackup n s u ∧
      Memset.Via permissions fill respond [sp + 345, sp + 386] u t
  else Memset.Via permissions fill respond [sp + 345, sp + 386] s t

/-- A set selector requires an owned copy. With the selector
clear all three saved vector pointers are null. -/
def SavedNullPair (flags : Flags) (m : Memory) (right : List UInt8) : Prop :=
  if flags.p2sh then NullBackup m right else EmptyCopy m sp

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The actual state of the verifier at the locking call and its
checked path from the entry with both scripts loaded. -/
structure NullLockCall (flags : Flags) (sig pk : List UInt8) (key : Script.Token)
    (t : State) : Prop where
  /-- The unlocking call returns the exact two inputs used by the continuation. -/
  path : ∃ s, NullUnlocked flags sig pk key s ∧
    ViaNullLock flags key.data.length s t
  /-- The actual interpreter arguments include the original consensus word. -/
  call : EvalCall coreRV64VerifyScriptBase sp 0x6028 (registers flags) 328
    (registers flags 11) 344 t
  /-- The verifier still holds the selected witness pointer. -/
  witness : t.regs 18 = selectedWitness coreRV64VerifyScriptBase (registers flags 12)
  /-- The spilled bit is from the original argument. -/
  bit : readLE t.mem (sp + 8) 8 = registers flags 13 &&& 1
  /-- The main stack retains its two items and their allocation rights. -/
  stack : ItemStack permissions live t.mem sp (headers 2) 2
    [(0, []), (payload 1, key.data)]
  /-- The saved stack has the correct contents for this selector. -/
  backup : SavedNullPair flags t.mem key.data
  /-- The verifier can recover its link, guard and original registers. -/
  saved : Saved t.mem sp 0xc0ffee (registers flags)
  /-- Both paths preserve the protected caller inputs. -/
  keep : ∀ a k, Protected live sp low (registers flags 15) a k →
    readLE t.mem a k = readLE (memory sig pk) a k

/-- The actual two-push return reaches the locking interpreter for
every flag word, following precisely the branch selected by P2SH. -/
theorem NullUnlocked.lock (h : NullUnlocked flags sig pk key s)
    (seq : Spend.EmptySignaturePush sig key) (small : pk.length ≤ 10000) :
    ∃ t, NullLockCall flags sig pk key t := by
  have inputs := resources flags sig small
  have frame := inputs.frame.1.mono inputs.subset
  have status := fun nz => (inputs.reserved.status nz).1
  have bit := (masks flags).2.2.2.2.1
  by_cases enabled : flags.p2sh = true
  · rw [ite_eq_left enabled] at bit
    obtain ⟨u, copied, ready⟩ := h.copied seq small bit
    obtain ⟨t, run, call, witness, flag, change⟩ := ready.fills small
    refine ⟨t, ⟨s, h, ?_⟩, call, witness, flag.trans bit.symm,
      ready.stack.written change frame inputs.reserved.frame status,
      ?_, change.2.2, fun a k safe => (change.1 _ _ safe.2.2).trans (ready.keep a k safe)⟩
    · rw [ViaNullLock, ite_eq_left enabled]
      exact ⟨u, copied, run⟩
    · rw [SavedNullPair, ite_eq_left enabled]
      exact ready.copy.written change
  rw [ite_eq_right enabled] at bit
  obtain ⟨pc, yes, main, witness, args, empty, saved, keep⟩ := h.frame
  have ctx := fillContext (flags := flags) small keep
  obtain ⟨t, path, call, selected, flag, change⟩ :=
    passStack ctx fills pc yes main args saved bit
  refine ⟨t, ⟨s, h, ?_⟩, call, selected.trans witness, flag,
    h.stack.written change frame inputs.reserved.frame status,
    ?_, change.2.2, fun a k safe => (change.1 _ _ safe.2.2).trans (keep a k safe)⟩
  · rw [ViaNullLock, ite_eq_right enabled]
    exact path
  · rw [SavedNullPair, ite_eq_right enabled]
    have words := change.2.1
    unfold Keeps at words
    simpa (disch := decide) only [EmptyCopy, words] using empty

/-- Starting with the two scripts in caller memory, both P2SH selector
values reach the second interpreter with exactly the given key. -/
theorem lockEmpty (flags : Flags) (seq : Spend.EmptySignaturePush sig key)
    (small : pk.length ≤ 10000) :
    ∃ t, NullLockCall flags sig pk key t := by
  obtain ⟨_, run⟩ := unlockEmpty flags seq small
  exact run.lock seq small

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
