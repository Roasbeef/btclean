import BtcLean.Impl.ISA.RV64.VerifyStackSavedRelease
import BtcLean.Impl.ISA.RV64.VerifyStackLock
import BtcLean.Impl.ISA.RV64.VerifyScriptStored
import BtcLean.Impl.ISA.RV64.VerifyBackupResultRoute
import BtcLean.Impl.ISA.RV64.VerifyBackupResultTest

/-!
  # Leaving VerifyScript with a saved stack of any size

  If the P2SH flag is set, the verifier keeps a copy of the unlocking stack.
  Before the main stack it releases that copy. This module covers the copy
  from the last status write to its release.

  Checked claims:
  * Writes outside the frame slot and the copy's region keep the copy.
  * Both verdicts store their status and load the copy's bounds.
  * The destructor releases every saved payload and then the array.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.StackBackup

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (Flags)
open StackItems
open Verify
open VerifyWitness (sp away)
open VerifySequencePool (permissions)
open VerifySequenceFixture (readable live)
open Flagged (backup registers savedStart resultSlot)

set_option maxRecDepth 65536

variable {m heap : Memory} {s t : State} {flags : Flags} {items : Items} {ok : Bool}
  {verdict code : Word}

/-- The end of the saved vector, or null without a copy. -/
def copyEnd (flags : Flags) (items : Items) : Word :=
  if flags.p2sh then cell items.length else 0

/-- Reads in the region of the saved copy are unchanged. -/
def CopyKept (m heap : Memory) : Prop :=
  ∀ (a : Word) k, 0x4300000 ≤ a.toNat → a.toNat + k ≤ 0x4390000 → readLE heap a k = readLE m a k

/-- The frame words of the copy are unchanged. -/
def SlotKept (m heap : Memory) : Prop :=
  ∀ i, i + 8 ≤ 24 → readLE heap (sp + 80 + word i) 8 = readLE m (sp + 80 + word i) 8

/-- The saved stack survives writes to other regions. -/
theorem SavedCopy.after (h : SavedCopy flags m items) (sized : Sized items)
    (limit : items.length ≤ 1000) (slot : SlotKept m heap) (region : CopyKept m heap) :
    SavedCopy flags heap items := by
  unfold SavedCopy at h ⊢
  split at h
  · rename_i enabled
    rw [ite_eq_left enabled]
    refine { h with
      header := h.header.after slot
      entries := h.entries.after (headersOfReads fun i k fit => ?_) fun a data member i hi => ?_ }
    · rw [savedFrom_length] at fit
      have loc : (backup + word i).toNat = 0x4300000 + i := by
        rw [BitVec.toNat_add, word, BitVec.toNat_ofNat]
        change (0x4300000 + i % 2 ^ 64) % 2 ^ 64 = _
        omega
      exact region _ _ (by omega) (by omega)
    obtain ⟨j, hj, eq⟩ := List.getElem_of_mem member
    rw [savedFrom_length] at hj
    rw [savedFrom_get items 0 j hj, Nat.zero_add] at eq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    have small := (sized _ (List.getElem_mem hj)).2
    have base := area_toNat (i := j) (by omega)
    have loc : (area j + word i).toNat = 0x4300000 + 24000 + 528 * j + i := by
      rw [BitVec.toNat_add, word, BitVec.toNat_ofNat]
      omega
    have same := region (area j + word i) 1 (by omega) (by omega)
    exact KeyHash.byte_of_read same
  rename_i disabled
  rw [ite_eq_right disabled]
  exact ⟨(slot 0 (by decide)).trans h.1, (slot 8 (by decide)).trans h.2.1,
    (slot 16 (by decide)).trans h.2.2⟩

/-- The template tests write to their own frame only. -/
theorem SavedCopy.routed (h : SavedCopy flags m items) (sized : Sized items)
    (limit : items.length ≤ 1000) (frame : Routed sp (templateLow sp) m heap) :
    SavedCopy flags heap items := by
  apply h.after sized limit
  · intro i fit
    rw [BitVec.add_assoc]
    have loc : ((80 : Word) + word i).toNat = 80 + i := by
      rw [word, BitVec.toNat_add, BitVec.toNat_ofNat]
      change (80 + i % 2 ^ 64) % 2 ^ 64 = 80 + i
      omega
    exact frame.1 _ (by rw [loc]; omega) (by rw [loc]; omega)
  intro a k low high
  have one : sp.toNat = 0x7d30 := rfl
  have two : (templateLow sp).toNat = 0x7cd0 := by decide
  exact frame.2.2.1 _ _ (away (by omega)) (away (by omega))

/-- The status word lies apart from the copy. -/
theorem SavedCopy.reported (h : SavedCopy flags m items) (sized : Sized items)
    (limit : items.length ≤ 1000) (code : Word) :
    SavedCopy flags (report m (registers flags 15) code) items := by
  apply h.after sized limit
  · intro i fit
    have gap : DisjointRead 0x4000 4 (sp + 80) 24 := away (by decide)
    exact (gap.field i 8 fit).read_store ..
  intro a k low high
  have loc : (0x4000 : Word).toNat = 0x4000 := rfl
  exact (show DisjointRead 0x4000 4 a k from away (by omega)).read_store ..

/-- The frame holds the bounds of the copy. -/
theorem SavedCopy.bounds (copy : SavedCopy flags m items) :
    readLE m (sp + 80) 8 = savedStart flags ∧ readLE m (sp + 88) 8 = copyEnd flags items ∧
    readLE m (sp + 96) 8 = copyEnd flags items := by
  unfold SavedCopy at copy
  unfold savedStart copyEnd
  split at copy
  · rename_i enabled
    simp only [enabled, ite_true]
    obtain ⟨first, last, cap⟩ := copy.header
    rw [BitVec.add_assoc] at last cap
    exact ⟨first, last, cap⟩
  rename_i disabled
  rw [ite_eq_right disabled, ite_eq_right disabled]
  exact copy

/-- The verifier has written its status and loaded the bounds of the copy. -/
def AtCopyRelease (flags : Flags) (items : Items) (verdict : Word) (s : State) : Prop :=
  s.pc = coreRV64VerifyScriptBase + 380 ∧
    Cursors (registers flags) sp 0x6028 verdict (savedStart flags) (copyEnd flags items)
      (copyEnd flags items - savedStart flags) s.regs

/-- With the flag set, every saved payload and the array are released. -/
def CopyDropped (flags : Flags) (items : Items) (s t : State) : Prop :=
  if flags.p2sh then SavedDeleted items s t else t = s

/-- The destructor continues at the main stack with the same verdict. -/
theorem AtCopyRelease.drop (entry : AtCopyRelease flags items verdict s)
    (copy : SavedCopy flags s.mem items) (nonempty : items ≠ []) (limit : items.length ≤ 1000)
    (env : Cleanup permissions live coreRV64VerifyScriptBase sp 0x6028 0xc0ffee
      (registers flags) s.mem) :
    ∃ t, CopyDropped flags items s t ∧ MainEntry coreRV64VerifyScriptBase t ∧
      Leaving (registers flags) sp 0x6028 verdict t.regs ∧ t.mem = s.mem := by
  obtain ⟨pc, cur⟩ := entry
  unfold SavedCopy at copy
  unfold savedStart copyEnd at cur
  unfold CopyDropped
  split at copy
  · rename_i enabled
    rw [ite_eq_left enabled, ite_eq_left enabled,
      show cell items.length - backup = word (24 * items.length) by
        rw [cell, BitVec.add_comm, BitVec.add_sub_cancel]] at cur
    obtain ⟨t, release, target, leave, same⟩ := copy.release nonempty limit env pc cur
    exact ⟨t, by rw [ite_eq_left enabled]; exact release, .inr target, leave, same⟩
  rename_i disabled
  rw [ite_eq_right disabled, ite_eq_right disabled] at cur
  exact ⟨s, by rw [ite_eq_right disabled], .inl ⟨pc, cur.2.1, cur.2.2.1⟩, cur.1, rfl⟩

/-- Acceptance and an unexpected witness store their status and load the
bounds of the copy. -/
theorem SavedCopy.publish (copy : SavedCopy flags s.mem items)
    (text : TemplateText permissions s.mem (templateLow sp) coreRV64VerifyScriptBase verdictCode)
    (decision : Decision coreRV64VerifyScriptBase sp 0x6028 (registers flags) s.mem ok s)
    (null : readLE s.mem (sp + 104) 8 = 0) :
    CheckedArrives permissions s (fun t =>
      AtCopyRelease flags items (if ok then 1 else 0) t ∧
      t.mem = report s.mem (registers flags 15) (finalCode ok)) := by
  have access : Span permissions.readable sp 720 := readable (by decide)
  have aligned : sp.toNat % 8 = 0 := by decide
  have status := fun nz => (resultSlot flags nz).1
  have separate := fun nz => (resultSlot flags nz).2.2.1
  have choose : CheckedArrives permissions s (fun t =>
      t.pc = coreRV64VerifyScriptBase + 934 ∧
      t.mem = report s.mem (registers flags 15) (finalCode ok) ∧
      Cursors (registers flags) sp 0x6028 (if ok then 1 else 0)
        (savedStart flags) (copyEnd flags items) (copyEnd flags items) t.regs) := by
    obtain ⟨pc, _, args⟩ := decision
    obtain ⟨addr, rs, heap⟩ := s
    dsimp only at pc
    subst addr
    cases ok
    · exact unexpectedWithCopy text.1 access aligned args copy.bounds status text.2.1
    · exact acceptWithCopy text.1 access aligned args copy.bounds status text.2.1
  obtain ⟨⟨addr, rs, heap⟩, path, dest, same, cur⟩ := choose
  dsimp only at dest same cur
  subst addr heap
  have image := path.mapped text.1 text.2.1.2
  have zero := (keeps_report (lo := 0) s.mem (finalCode ok) separate
    104 (by decide) (by decide)).trans null
  obtain ⟨t, skip, pc, mem, ready⟩ := noProgramWithCopy image access aligned cur zero text.2.1
  exact ⟨t, path.trans skip, ⟨pc, ready⟩, mem⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.StackBackup
