import BtcLean.Impl.ISA.RV64.VerifyBackupSpace

/-!
  # Storage for a saved stack of any legal size

  With P2SH on, VerifyScript copies the whole stack that the unlocking
  script leaves behind. The pool for two items has only two payload sites.
  This one serves every stack the interpreter admits: up to 1,000 items of
  up to 520 bytes. The copy lies above all active arrays and below the
  reader buffers.

  Checked claims:
  * The array and each payload have separate storage in one fixed region.
  * The two allocation sites of the copy loop receive exactly these
    addresses. Every answer of the original pool is retained.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.StackBackup

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Scan (Framed)
open VerifyWitness (sp allocate)
open VerifySequencePool (permissions respond)
open Flagged (backup)
open Verify

set_option maxRecDepth 65536

variable {m heap : Memory} {s t : State} {a : Word} {i j n k : Nat}

/-- The saved header of the item at this index. -/
def cell (i : Nat) : Word := backup + word (24 * i)

/-- The saved payload of the item at this index. -/
def area (i : Nat) : Word := backup + word (24000 + 528 * i)

/-- The array and all payloads fit in this many bytes. -/
def regionSize : Nat := 0x90000

/-- The address of a saved header. -/
theorem cell_toNat (legal : i ≤ 1000) : (cell i).toNat = 0x4300000 + 24 * i := by
  rw [cell, BitVec.toNat_add, word, BitVec.toNat_ofNat]
  change (0x4300000 + 24 * i % 2 ^ 64) % 2 ^ 64 = _
  omega

/-- The address of a saved payload. -/
theorem area_toNat (legal : i ≤ 1000) : (area i).toNat = 0x4300000 + 24000 + 528 * i := by
  rw [area, BitVec.toNat_add, word, BitVec.toNat_ofNat]
  change (0x4300000 + (24000 + 528 * i) % 2 ^ 64) % 2 ^ 64 = _
  omega

/-- The next header follows after 24 bytes. -/
theorem cell_succ (i : Nat) : cell i + 24 = cell (i + 1) := by
  rw [cell, cell, BitVec.add_assoc]
  congr 1
  change word (24 * i) + word 24 = _
  rw [word, word, word, ← BitVec.ofNat_add]
  rfl

/-- The index of a saved header. -/
def cellIndex (slot : Word) : Nat := (slot - backup).toNat / 24

/-- The index is recovered from the address. -/
theorem cellIndex_cell (legal : i ≤ 1000) : cellIndex (cell i) = i := by
  rw [cellIndex, cell, BitVec.add_comm, BitVec.add_sub_cancel, word, BitVec.toNat_ofNat]
  omega

/-- The original pool answers first. The two allocation sites of the copy
loop get the array and the payload of the current index. -/
def stackReply (s : State) : Option State :=
  respond s <|>
    if s.pc = coreRV64OperatorNewBase ∧ s.regs 2 = sp then
      if s.regs 1 = coreRV64VerifyScriptBase + 748 ∧ 1 ≤ (s.regs 10).toNat ∧
          (s.regs 10).toNat ≤ 24000 then
        some (allocate s backup)
      else if s.regs 1 = coreRV64VerifyScriptBase + 772 ∧ cellIndex (s.regs 21) < 1000 ∧
          1 ≤ (s.regs 10).toNat ∧ (s.regs 10).toNat ≤ 520 then
        some (allocate s (area (cellIndex (s.regs 21))))
      else none
    else none

/-- Extending the pool retains every answer of the original service. -/
theorem stackReply_kept (answer : respond s = some t) : stackReply s = some t := by
  rw [stackReply, answer]
  rfl

/-- The array request of a stack with 1 to 1,000 items gets the region's start. -/
theorem arrayReply (pc : s.pc = coreRV64OperatorNewBase) (stack : s.regs 2 = sp)
    (link : s.regs 1 = coreRV64VerifyScriptBase + 748) (arg : s.regs 10 = word (24 * n))
    (pos : 0 < n) (limit : n ≤ 1000) : stackReply s = some (allocate s backup) := by
  have blank : respond s = none := by
    rw [VerifySequencePool.atNew pc, VerifySequencePool.allocation, link]
    rfl
  have len : (s.regs 10).toNat = 24 * n := by
    rw [arg, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [stackReply, blank, ite_eq_left ⟨pc, stack⟩, len,
    ite_eq_left ⟨link, by omega, by omega⟩]
  rfl

/-- The payload request for a nonempty item gets the storage of its index. -/
theorem payloadReply (pc : s.pc = coreRV64OperatorNewBase) (stack : s.regs 2 = sp)
    (link : s.regs 1 = coreRV64VerifyScriptBase + 772) (arg : s.regs 10 = word n)
    (slot : s.regs 21 = cell i) (legal : i < 1000) (pos : 0 < n) (size : n ≤ 520) :
    stackReply s = some (allocate s (area i)) := by
  have blank : respond s = none := by
    rw [VerifySequencePool.atNew pc, VerifySequencePool.allocation, link]
    rfl
  have len : (s.regs 10).toNat = n := by
    rw [arg, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [stackReply, blank, ite_eq_left ⟨pc, stack⟩, link, len, slot, cellIndex_cell legal.le,
    ite_eq_right (fun h => (by decide : coreRV64VerifyScriptBase + 772 ≠
      coreRV64VerifyScriptBase + 748) h.1), ite_eq_left ⟨rfl, legal, pos, size⟩]
  rfl

/-- The same resolved memmove contract holds at the copy sites. -/
theorem moves (live : Word → Prop) : Memmove.Runtime permissions live 0x5300 stackReply := by
  intro n s req
  obtain ⟨t, reply, back⟩ := VerifySequencePool.moves live n s req
  exact ⟨t, stackReply_kept reply, back⟩

/-- The header array of a legal stack is fresh above all earlier storage. -/
theorem arraySpace (pos : 0 < n) (limit : n ≤ 1000) :
    Heap.Fresh (fun x => x.toNat < backup.toNat) permissions.readable
      permissions.writable 0 0 backup (24 * n) :=
  SequencePool.space VerifySequencePool.access (by decide)
    (by change 0x4300000 + 24 * n ≤ 0x90000000; omega) (by decide)
    (fun _ lo _ => Nat.not_lt.mpr lo)

/-- Each payload has fresh storage above the array and all earlier payloads. -/
theorem areaSpace (legal : i < 1000) (bound : n ≤ 520) :
    Heap.Fresh (fun x => x.toNat < (area i).toNat) permissions.readable
      permissions.writable 0 0 (area i) n := by
  have eq := area_toNat legal.le
  apply SequencePool.space VerifySequencePool.access _ _ _ (fun _ lo _ => Nat.not_lt.mpr lo)
  all_goals rw [eq]; omega

/-- Every header is writable and aligned. -/
theorem cellWrite (legal : i < 1000) :
    Span permissions.writable (cell i) 24 ∧ (cell i).toNat % 8 = 0 :=
  ⟨(arraySpace (n := 1000) (by decide) (by decide)).2.1.field (24 * i) 24 (by omega), by
    rw [cell_toNat legal.le]; omega⟩

/-- Objects below the region are separate from a header and its payload. -/
theorem cellBefore (legal : i < 1000) (bound : n ≤ 520) (early : a.toNat + k ≤ backup.toNat) :
    DisjointRead (cell i) 24 a k ∧ DisjointRead (area i) n a k := by
  have hi : a.toNat + k ≤ 2 ^ 64 := early.trans (by decide)
  have base : backup.toNat = 0x4300000 := rfl
  have one := cell_toNat legal.le
  have two := area_toNat legal.le
  exact ⟨EngineWitness.separate (by omega) hi (.inr (by omega)),
    EngineWitness.separate (by omega) hi (.inr (by omega))⟩

/-- Headers and payloads of different items are separate, and so are the
header and the payload of one item. -/
theorem cellApart (first : i < 1000) (second : j < 1000) (bound : n ≤ 520) :
    DisjointRead (area i) n (cell j) 24 ∧
    (i ≠ j → DisjointRead (cell i) 24 (cell j) 24) ∧
    (i ≠ j → k ≤ 520 → DisjointRead (area i) n (area j) k) ∧
    (k ≤ 520 → DisjointRead (cell i) 24 (area j) k) := by
  have c₁ := cell_toNat first.le
  have c₂ := cell_toNat second.le
  have a₁ := area_toNat first.le
  have a₂ := area_toNat second.le
  refine ⟨?_, fun ne => ?_, fun ne small => ?_, fun small => ?_⟩ <;>
    apply EngineWitness.separate <;> omega

/-- A write to one item stays within the region. -/
theorem cellFrame (legal : i < 1000) (bound : n ≤ 520)
    (effect : ∀ a k, DisjointRead (cell i) 24 a k → DisjointRead (area i) n a k →
      readLE heap a k = readLE m a k) : Framed m heap backup regionSize := by
  intro a k gap
  exact effect a k (gap.storeField (24 * i) 24 (by unfold regionSize; omega))
    (gap.storeField (24000 + 528 * i) n (by unfold regionSize; omega))

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.StackBackup
