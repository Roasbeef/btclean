import BtcLean.Impl.ISA.RV64.VerifyBackupWrites

/-!
  # The RV64 P2SH-enabled copy after two unlocking pushes

  The two original buffers determine the allocation sizes. The
  original script arguments and all protected caller reads survive
  the loop, including the case where just one item uses memmove.

  Checked claims:
  * The verifier reaches its common locking-script setup through three allocations.
  * The original stack and saved copy coexist with exactly the same two payloads.
  * The caller retains the flag bit, witness, return link and saved registers.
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

/-- The linked path from the first interpreter return through all
three allocations and the final installation of the saved stack. -/
def ViaBackup (ptr address : Word) (left right : Nat) (s t : State) : Prop :=
  ∃ u v, ViaBackupNew (coreRV64VerifyScriptBase + 748) 48 backup s u ∧
    ViaBackupPair ptr address left right u v ∧ CheckedTrace permissions v t

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The common continuation keeps both stacks and the verifier
frame for a P2SH-enabled signature and key. -/
structure CopiedPair (flags : Flags) (sig pk : List UInt8) (ptr address : Word)
    (left right : List UInt8) (t : State) : Prop where
  /-- Both items have been installed at the join. -/
  pc : t.pc = coreRV64VerifyScriptBase + 254
  /-- The original argument registers are restored. -/
  args : Live (registers flags) sp 0x6028 t.regs
  /-- The selected witness still points into the caller's memory. -/
  witness : t.regs 18 = selectedWitness coreRV64VerifyScriptBase (registers flags 12)
  /-- The main vector is the locking script's argument. -/
  main : t.regs 26 = sp + 56
  /-- The P2SH selector is still set. -/
  bit : readLE t.mem (sp + 8) 8 = 1
  /-- The verifier still owns the original stack. -/
  stack : MainStack permissions live t.mem sp (headers 2) 2 [(ptr, left), (address, right)]
  /-- The verifier separately owns the copy. -/
  copy : BackupStack t.mem left right
  /-- The verifier's saved registers and guard are intact. -/
  saved : Saved t.mem sp 0xc0ffee (registers flags)
  /-- Every protected caller input is preserved. -/
  keep : ∀ a k, Protected live sp low (registers flags 15) a k →
    readLE t.mem a k = readLE (memory sig pk) a k

/-- An actual successful two-push return with the P2SH bit set
runs the checked backup loop and reaches the common continuation
with two independently owned copies of the same data. -/
theorem Unlocked.copied (h : Unlocked flags sig pk [signature, key] array capacity
    [(ptr, signature.data), (address, key.data)] s)
    (seq : Spend.PushSequence sig [signature, key]) (small : pk.length ≤ 10000)
    (onFlag : registers flags 13 &&& 1 = 1) :
    ∃ t, ViaBackup ptr address signature.data.length key.data.length s t ∧
      CopiedPair flags sig pk ptr address signature.data key.data t := by
  obtain ⟨rfl, rfl, left, right⟩ := h.backupInputs seq
  obtain ⟨pc, yes, main, witness, args, _, saved, keep⟩ := h.frame
  have code := h.backupCode small
  obtain ⟨u, alloc, next, active, stack, keyArg, dst, src, last, count, bit, pointer, spill⟩ :=
    backupStart code pc args onFlag main yes h.stack.header
  have frame : Span live sp 720 := kept (by decide)
  have slots : DisjointRead sp 720 (headers 2) 48 := h.stack.apart frame
  have short : ∀ {a n}, DisjointRead sp 720 a n → DisjointRead sp 24 a n :=
    fun gap i hi => le_trans (by decide : 24 ≤ 720) (gap i hi)
  have left' := left.after spill (short (by simpa using slots.field 0 24 (by decide)))
    (short ((h.stack.owned.fresh (by simp)).apart frame).flip)
  have right' := right.after spill (short (slots.field 24 24 (by decide)))
    (short ((h.stack.owned.fresh (by simp)).apart frame).flip)
  have image := code.spilled spill
  obtain ⟨v, both, ready, regs, selected, header, first, second, change⟩ :=
    backupPair image next active dst src last left' right'
  have length : readLE v.mem sp 8 = 48 :=
    (change _ _ (by simpa using backupApart.field 0 8 (by decide))).trans count
  obtain ⟨t, path, atJoin, held, chosen, original, copy, write⟩ :=
    publishBackup (image.stored change) ready regs length
      ((change _ _ (backupApart.field 16 8 (by decide))).trans pointer)
      left.pos left.bound right.pos right.bound first second
  have writes : BackupWrites s.mem t.mem := ⟨_, _, spill, change, write⟩
  have flag : readLE t.mem (sp + 8) 8 = 1 :=
    (write _ _ (DisjointRead.atOffsets _ (by decide))).trans
      ((change _ _ (backupApart.field 8 8 (by decide))).trans bit)
  exact ⟨t, ⟨u, v, alloc, both, path⟩, atJoin, held,
    chosen.trans (selected.trans (keyArg.trans witness)), original.trans (header.trans stack),
    flag, writes.active h.stack left right, copy, writes.saved saved,
    fun a k safe => (writes.protected (r := registers flags) safe).trans (keep a k safe)⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
