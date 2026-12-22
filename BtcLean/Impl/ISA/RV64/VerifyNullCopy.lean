import BtcLean.Impl.ISA.RV64.VerifyNullCopied

/-!
  # Joining the RV64 P2SH copy after an empty signature

  Checked claims:
  * The enabled branch returns to the verifier with two independent key copies.
  * Both first elements remain null and the caller's original inputs survive.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Core
open VerifyWitness (sp)

set_option maxRecDepth 65536

open BtcLean.Impl.ISA.TokenizerImages
open Verify
variable {r : Nat → Word} {s t : State} {src a : Word} {n : Nat}
open VerifySequenceFixture (live kept)
open SequencePool (headers)
open BtcLean.Script (Flags)
variable {sig pk : List UInt8} {flags : Flags} {key : Script.Token}
variable [supplied : Core.CallerMemory (BitVec 64)]

/-- When P2SH is enabled the empty signature and original key reach
the common continuation with both stacks intact. -/
theorem NullUnlocked.copied (h : NullUnlocked flags sig pk key s)
    (seq : Spend.EmptySignaturePush sig key) (small : pk.length ≤ 10000)
    (onFlag : registers flags 13 &&& 1 = 1) :
    ∃ t, ViaNullBackup key.data.length s t ∧ NullCopied flags sig pk key t := by
  obtain ⟨read, left, right⟩ := h.sourceSlots seq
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

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
