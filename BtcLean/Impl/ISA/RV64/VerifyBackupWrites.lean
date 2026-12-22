import BtcLean.Impl.ISA.RV64.VerifyBackupInstall

/-!
  # Preserving the original RV64 stack during backup

  The caller spill, the allocated region and the installed header
  are the only writes. The active array and both original payloads
  have to survive independently of the saved copies.

  Checked claims:
  * The caller retains the guard, return link and all saved registers.
  * Protected inputs remain unchanged throughout the three writes.
  * The active two-element stack still owns the original payloads.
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

variable {left right : List UInt8}

/-- The backup changes the three spills, the newly allocated memory
and the saved vector, in that order. -/
def BackupWrites (m heap : Memory) : Prop :=
  ∃ before after, Framed m before sp 24 ∧ Framed before after backup 3072 ∧
    Framed after heap (sp + 80) 24

/-- The caller frame is separate from all three backup allocations. -/
theorem backupApart : DisjointRead backup 3072 sp 720 :=
  EngineWitness.separate (by decide) (by decide) (.inr (by decide))

/-- Protected data remains outside the spills, backup storage and
the new header. -/
theorem BackupWrites.protected (effect : BackupWrites m heap)
    (safe : Protected live sp low (r 15) a n) : readLE heap a n = readLE m a n := by
  obtain ⟨b, c, spill, copy, install⟩ := effect
  have far : DisjointRead backup 3072 a n := by
    intro i hi
    have before : (a + BitVec.ofNat 64 i).toNat < 0x4000000 := safe.1.2 i hi
    by_contra! hit
    have lo := (SequencePool.region (by decide : backup.toNat + 3072 ≤ 2 ^ 64) hit).1
    exact (not_lt_of_ge lo) (before.trans_le (by decide))
  have short : DisjointRead sp 24 a n := fun i hi =>
    le_trans (by decide : 24 ≤ 720) (safe.2.2.1 i hi)
  exact (install _ _ (safe.2.2.1.storeField 80 24 (by decide))).trans
    ((copy _ _ far).trans (spill _ _ short))

/-- The completed copy leaves the verifier's saved registers, return
address and canary intact. -/
theorem BackupWrites.saved (effect : BackupWrites m heap) (h : Saved m sp 0xc0ffee r) :
    Saved heap sp 0xc0ffee r := by
  obtain ⟨b, c, spill, copy, install⟩ := effect
  apply h.after
  intro off lo hi
  have suffix : DisjointRead (sp + 80) 24 (sp + off) 8 := by
    apply DisjointRead.atOffsets
    intro i
    rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    have := i.isLt
    change 24 ≤ (2 ^ 64 - 80 + (off.toNat + i.val % 2 ^ 64) % 2 ^ 64) % 2 ^ 64
    omega
  exact (install _ _ suffix).trans ((keeps_outside copy backupApart (lo := 600) off lo hi).trans
    (keeps_upper spill off (by omega) hi))

/-- A disjoint original item remains readable after the spill,
both copies and the final installation. -/
theorem BackupWrites.item (effect : BackupWrites m heap) (h : BackupItem m src buf xs)
    (header : DisjointRead sp 720 src 24) (payload : DisjointRead sp 720 buf xs.length) :
    BackupItem heap src buf xs := by
  obtain ⟨_, _, spill, copy, install⟩ := effect
  have initial := h.after spill (fun i hi => le_trans (by decide : 24 ≤ 720) (header i hi))
    (fun i hi => le_trans (by decide : 24 ≤ 720) (payload i hi))
  exact (initial.stored copy).after install (header.storeField 80 24 (by decide))
    (payload.storeField 80 24 (by decide))

/-- Both original items and all three outer cursors survive the
allocation, transfer and installation of the saved stack. -/
theorem BackupWrites.active (effect : BackupWrites m heap)
    (stack : MainStack permissions live m sp (headers 2) 2 [(ptr, left), (address, right)])
    (first : BackupItem m (headers 2) ptr left)
    (second : BackupItem m (headers 2 + 24) address right) :
    MainStack permissions live heap sp (headers 2) 2 [(ptr, left), (address, right)] := by
  have frame : Span live sp 720 := kept (by decide)
  have slots : DisjointRead sp 720 (headers 2) 48 := stack.apart frame
  have one := effect.item first (by simpa using slots.field 0 24 (by decide))
    ((stack.owned.fresh (by simp)).apart frame).flip
  have two := effect.item second (slots.field 24 24 (by decide))
    ((stack.owned.fresh (by simp)).apart frame).flip
  refine { stack with header := stack.header.after ?_, entries := ?_ }
  · obtain ⟨_, _, spill, copy, install⟩ := effect
    have gap : DisjointRead (sp + 80) 24 (sp + 56) 24 := DisjointRead.atOffsets _ (by decide)
    have lowGap : DisjointRead sp 24 (sp + 56) 24 :=
      EngineWitness.separate (by decide) (by decide) (.inl (by decide))
    intro i hi
    exact (install _ _ (gap.field i 8 hi)).trans
      ((copy _ _ ((backupApart.field 56 24 (by decide)).field i 8 hi)).trans
        (spill _ _ (lowGap.field i 8 hi)))
  · intro i hi
    change i < 2 at hi
    interval_cases i
    · exact one.holds
    · exact two.holds

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged
