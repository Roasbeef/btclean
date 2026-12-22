import BtcLean.Impl.ISA.RV64.VerifyBackupFills

/-!
  # The second RV64 EvalScript call under both P2SH settings

  The original bit selects a three-allocation copy or a direct jump
  to the fills. The locking interpreter always receives the original
  stack, and the verifier retains a separate copy exactly when the
  selector is set.

  Checked claims:
  * Both routes reach the measured locking call with the same script arguments.
  * The original witness, flag selector, transaction and saved registers survive.
  * The installed copy and its ownership depend on the actual P2SH bit.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open VerifyWitness (sp allocate)
open VerifySequencePool (permissions respond)

set_option maxRecDepth 65536

open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open Verify

variable {r : Nat → Word} {m heap : Memory} {s t : State}
  {slot src buf a : Word} {xs : List UInt8} {n : Nat}
open VerifySequenceFixture (frames live bounded kept outside)
open VerifyWitness (low away fill)
open SequencePool (headers Earlier)
open StackItems (Items)
open BtcLean.Script (Flags)

variable {sig pk : List UInt8} {flags : Flags} {tokens : List Script.Token}
  {array ptr address : Word} {capacity : Nat} {items : Items}
  {signature key : Script.Token}

open VerifySequencePool (fills)

/-- The route through the two fills includes a complete backup if
and only if the original P2SH selector was set. -/
def ViaLock (flags : Flags) (ptr address : Word) (n k : Nat) (s t : State) : Prop :=
  if flags.p2sh then
    ∃ u, ViaBackup ptr address n k s u ∧
      Memset.Via permissions fill respond [sp + 345, sp + 386] u t
  else Memset.Via permissions fill respond [sp + 345, sp + 386] s t

/-- A set selector requires an owned copy. With the selector
clear all three saved vector pointers are null. -/
def SavedPair (flags : Flags) (m : Memory) (left right : List UInt8) : Prop :=
  if flags.p2sh then BackupStack m left right else EmptyCopy m sp

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The actual state of the verifier at the locking call and its
checked path from the entry with both scripts loaded. -/
structure LockCall (flags : Flags) (sig pk : List UInt8) (signature key : Script.Token)
    (ptr address : Word) (t : State) : Prop where
  /-- The unlocking call returns the exact two inputs used by the continuation. -/
  path : ∃ s, Unlocked flags sig pk [signature, key] (headers 2) 2
      [(ptr, signature.data), (address, key.data)] s ∧
    ViaLock flags ptr address signature.data.length key.data.length s t
  /-- The actual interpreter arguments include the original consensus word. -/
  call : EvalCall coreRV64VerifyScriptBase sp 0x6028 (registers flags) 328
    (registers flags 11) 344 t
  /-- The verifier still holds the selected witness pointer. -/
  witness : t.regs 18 = selectedWitness coreRV64VerifyScriptBase (registers flags 12)
  /-- The spilled bit is from the original argument. -/
  bit : readLE t.mem (sp + 8) 8 = registers flags 13 &&& 1
  /-- The main stack retains its two items and their allocation rights. -/
  stack : MainStack permissions live t.mem sp (headers 2) 2
    [(ptr, signature.data), (address, key.data)]
  /-- The saved stack has the correct contents for this selector. -/
  backup : SavedPair flags t.mem signature.data key.data
  /-- The verifier can recover its link, guard and original registers. -/
  saved : Saved t.mem sp 0xc0ffee (registers flags)
  /-- Both paths preserve the protected caller inputs. -/
  keep : ∀ a k, Protected live sp low (registers flags 15) a k →
    readLE t.mem a k = readLE (memory sig pk) a k

/-- The actual two-push return reaches the locking interpreter for
every flag word, following precisely the branch selected by P2SH. -/
theorem Unlocked.lock (h : Unlocked flags sig pk [signature, key] array capacity
    [(ptr, signature.data), (address, key.data)] s)
    (seq : Spend.PushSequence sig [signature, key]) (small : pk.length ≤ 10000) :
    ∃ t, LockCall flags sig pk signature key ptr address t := by
  obtain ⟨rfl, rfl, _, _⟩ := h.backupInputs seq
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
    · rw [ViaLock, ite_eq_left enabled]
      exact ⟨u, copied, run⟩
    · rw [SavedPair, ite_eq_left enabled]
      exact ready.copy.written change
  rw [ite_eq_right enabled] at bit
  obtain ⟨pc, yes, main, witness, args, empty, saved, keep⟩ := h.frame
  have ctx := fillContext (flags := flags) small keep
  obtain ⟨t, path, call, selected, flag, change⟩ :=
    passStack ctx fills pc yes main args saved bit
  refine ⟨t, ⟨s, h, ?_⟩, call, selected.trans witness, flag,
    h.stack.written change frame inputs.reserved.frame status,
    ?_, change.2.2, fun a k safe => (change.1 _ _ safe.2.2).trans (keep a k safe)⟩
  · rw [ViaLock, ite_eq_right enabled]
    exact path
  · rw [SavedPair, ite_eq_right enabled]
    have words := change.2.1
    unfold Keeps at words
    simpa (disch := decide) only [EmptyCopy, words] using empty

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
