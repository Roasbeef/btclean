import BtcLean.Impl.ISA.RV64.VerifyZeroUnlock
import BtcLean.Impl.ISA.RV64.VerifyNullLock

/-!
  # The second RV64 interpreter call after an encoded empty push

  The first interpreter returned an occupied null slot and a key.
  The backup path uses the length of that key and the P2SH flag.
  It keeps the original script and its encoding in caller memory.

  Checked claims:
  * Either selector reaches the locking call with the same two items.
  * An enabled selector preserves a second, independently allocated key.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core
open BtcLean.Script (Flags)
open Verify
open SequencePool (headers payload)
open VerifyWitness (sp)
open VerifySequenceFixture (live kept)
open VerifySequencePool (permissions fills)

set_option maxRecDepth 65536

variable [supplied : Core.CallerMemory (BitVec 64)]
  {sig pk : List UInt8} {flags : Flags} {key : Script.Token} {s t : State}

/-- The linked stack fixes both the key pointer and the first null header. -/
private theorem NullUnlocked.sourceSlotsOfBounds (h : NullUnlocked flags sig pk key t)
    (bounds : 0 < key.data.length ∧ key.data.length ≤ 520) :
    Span permissions.readable (headers 2) 24 ∧
    Output.Header t.mem (headers 2) 0 0 0 ∧
    BackupItem t.mem (headers 2 + 24) (payload 1) key.data := by
  obtain ⟨pos, bound⟩ := bounds
  have read : Span permissions.readable (headers 2) 48 := h.stack.slots.1.2.1
  have own := h.stack.owned.fresh (ptr := payload 1) (bytes := key.data) (by simp) pos
  refine ⟨by simpa using read.field 0 24 (by decide), h.stack.entries.head.1, pos, bound,
    read.field 24 24 (by decide), by decide, own.1.2.1, by decide, ?_,
    h.stack.entries.tail.head⟩
  change 0x4000400 + key.data.length ≤ 0x4300000
  omega

/-- When P2SH is enabled the empty signature and original key reach
the common continuation with both stacks intact. -/
private theorem NullUnlocked.copiedOfBounds (h : NullUnlocked flags sig pk key s)
    (bounds : 0 < key.data.length ∧ key.data.length ≤ 520) (small : pk.length ≤ 10000)
    (onFlag : registers flags 13 &&& 1 = 1) :
    ∃ t, ViaNullBackup key.data.length s t ∧ NullCopied flags sig pk key t := by
  obtain ⟨read, left, right⟩ := h.sourceSlotsOfBounds bounds
  obtain ⟨pc, yes, main, witness, args, _, saved, keep⟩ := h.frame
  have code := h.backupCode small
  obtain ⟨u, alloc, next, active, stack, keyArg, dst, src, last, count, bit, pointer, spill⟩ :=
    backupStart code pc args onFlag main yes h.stack.header
  have frame : Span live sp 720 := kept (by decide)
  have slots : DisjointRead sp 720 (headers 2) 48 := h.stack.apart frame
  have short : ∀ {a n}, DisjointRead sp 720 a n → DisjointRead sp 24 a n :=
    fun gap i hi => le_trans (by decide : 24 ≤ 720) (gap i hi)
  have left' := left.after (fun i hi => spill _ _
      ((short (a := headers 2) (n := 24)
        (by simpa using slots.field 0 24 (by decide))).field i 8 hi))
  have right' := right.after spill (short (slots.field 24 24 (by decide)))
    (short ((h.stack.owned.fresh (by simp) right.pos).apart frame).flip)
  have image := code.spilled spill
  obtain ⟨v, both, ready, regs, selected, header, first, second, change⟩ :=
    backupNullPair image next active dst src last read left' right'
  have length : readLE v.mem sp 8 = 48 :=
    (change _ _ (by simpa using backupApart.field 0 8 (by decide))).trans count
  obtain ⟨t, path, atJoin, held, chosen, original, copy, write⟩ :=
    publishNullBackup (image.stored change) ready regs length
      ((change _ _ (backupApart.field 16 8 (by decide))).trans pointer)
      right.pos right.bound first second
  have writes : BackupWrites s.mem t.mem := ⟨_, _, spill, change, write⟩
  have flag : readLE t.mem (sp + 8) 8 = 1 :=
    (write _ _ (DisjointRead.atOffsets _ (by decide))).trans
      ((change _ _ (backupApart.field 8 8 (by decide))).trans bit)
  exact ⟨t, ⟨u, v, alloc, both, path⟩, atJoin, held,
    chosen.trans (selected.trans (keyArg.trans witness)), original.trans (header.trans stack),
    flag, writes.nullActive h.stack right, copy, writes.saved saved,
    fun a k safe => (writes.protected (r := registers flags) safe).trans (keep a k safe)⟩

/-- The actual two-push return reaches the locking interpreter for
every flag word, following precisely the branch selected by P2SH. -/
theorem NullUnlocked.lockOfBounds (h : NullUnlocked flags sig pk key s)
    (bounds : 0 < key.data.length ∧ key.data.length ≤ 520) (small : pk.length ≤ 10000) :
    ∃ t, NullLockCall flags sig pk key t := by
  have inputs := resources flags sig small
  have frame := inputs.frame.1.mono inputs.subset
  have status := fun nz => (inputs.reserved.status nz).1
  have bit := (masks flags).2.2.2.2.1
  by_cases enabled : flags.p2sh = true
  · rw [ite_eq_left enabled] at bit
    obtain ⟨u, copied, ready⟩ := h.copiedOfBounds bounds small bit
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

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
