import BtcLean.Impl.ISA.HeapScriptSnoc
import BtcLean.Impl.ISA.RV64.CoreDeleteLive

/-!
  # The start of FindAndDelete on RV64

  The function returns at once when the pattern is empty. Otherwise it sets
  up an empty result and an iterator at the first byte of the script.

  Checked claims:
  * The scan starts with an empty result and no matches.
  * The epilogue restores the caller and leaves the memory alone.
-/

namespace BtcLean.Impl.ISA.RV64.CoreSpend

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put_apply DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (saved)
open StackBlock (spots)
open X86 (Slots Counts.low Counts.value Counts.signed Counts.add Counts.same StackReads.foreign)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {r g : Nat → Word}
  {sp cell script pattern back guard ptr pptr : Word} {cap pcap found : Nat}
  {code pat : List UInt8}

/-- The table entry of the stack guard, relative to the function. -/
theorem deleteGuard : coreRV64FindAndDeleteBase + 7064122#64 = guardSlot := by decide

/-- The slots that the setup writes. -/
def startSpots : List (Word × Nat) := [(0, 16), (64, 48), (120, 104)]

/-- The state of the scan before the first opcode. -/
structure DeleteStart (m : Memory) (g : Nat → Word) (sp guard back script pattern ptr : Word)
    (size : Nat) (t : State) : Prop where
  /-- The insertion of nothing comes first. -/
  pc : t.pc = delete + 114
  /-- The registers of the scan. -/
  live : DeleteLive g t.regs sp script pattern (ptr + word size) 0
  /-- S0: the start of the kept bytes. -/
  first : t.regs 8 = ptr
  /-- S11: the iterator. -/
  cur : t.regs 27 = ptr
  /-- S6: the size field of the result. -/
  size : t.regs 22 = word 0
  /-- The written slots. -/
  keep : Changes (spots sp startSpots) m t.mem
  /-- The saved words. -/
  saved : Slots t.mem sp (deleteSaved g guard back)
  /-- The spilled addresses. -/
  args : Slots t.mem sp (deleteArgs sp)
  /-- The iterator in memory. -/
  iter : readLE t.mem (sp + 64#64) 8 = ptr
  /-- The empty result. -/
  empty : readLE t.mem (sp + 100#64) 4 = word 0

/-- The prologue finds a nonempty pattern. -/
theorem deleteEnter (code : Linked p m) (room : Room p 4096 224 0 sp)
    (top : r 2 = sp + 224#64) (kept : ∀ j ∈ saved, r j = g j) (link : r 1 = back)
    (seen : GuardSeen p m (sp - BitVec.ofNat 64 4096) 4320 cell guard)
    (one : r 10 = script) (two : r 11 = pattern)
    (access : DataAccess p.readable (pattern + 28#64) 4)
    (field : readLE m (pattern + 28#64) 4 = word (sizeField pcap pat.length))
    (short : pat.length < 2 ^ 30) (form : pcap = 0 → pat.length ≤ 28) (some : 0 < pat.length) :
    CheckedArrives p ⟨delete + 0, r, m⟩ (fun t => t.pc = delete + 60 ∧ t.regs 2 = sp ∧
      t.regs 21 = pattern ∧ t.regs 24 = script ∧ Changes (spots sp [(104, 8), (120, 104)]) m t.mem ∧
      Slots t.mem sp (deleteSaved g guard back) ∧ t.regs 3 = g 3 ∧ t.regs 4 = g 4) := by
  have ex := (code .delete).2
  replace code := (code .delete).1
  simp only [Code.base, Code.image] at code ex
  have s1 := seen.slotRead
  have s2 := seen.read
  rw [saved_all] at kept
  by_cases none : pcap = 0
  · rw [sizeField, ite_eq_left none] at field
    have le := form none
    have value := Counts.value (n := pat.length) (by omega)
    have sign := Counts.signed (n := pat.length) (by omega)
    have some2 : (word pat.length == 0#64) = false := by
      rw [show 0#64 = word 0 from rfl, Counts.same (by omega) (by decide)]
      simpa using some.ne'
    rv_steps 16 code ex room [top, deleteGuard, one, two, field, value, sign, some2, seen.slot,
      seen.value, StackReads.foreign seen.slotGap, StackReads.foreign seen.gap,
      le]
    refine ⟨_, .refl, rfl, rfl, rfl, rfl, ?_, ?_, kept.1, kept.2.1⟩
    · rv_spots
    · simp only [Slots, deleteSaved, List.forall_mem_cons]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by simp⟩ <;>
        rv_norm [kept, link]
  · rw [sizeField, ite_eq_right none] at field
    have value := Counts.value (n := pat.length + 29) (by omega)
    have low := Counts.low (n := pat.length + 29) (by omega)
    have sign := Counts.signed (n := pat.length + 29) (by omega)
    have sign2 := Counts.signed (n := pat.length) (by omega)
    have less : word (pat.length + 29) + 18446744073709551587#64 = word pat.length := by
      rw [← Counts.add, BitVec.add_assoc]
      exact BitVec.add_zero _
    have some2 : (word pat.length == 0#64) = false := by
      rw [show 0#64 = word 0 from rfl, Counts.same (by omega) (by decide)]
      simpa using some.ne'
    rv_steps 16 code ex room [top, deleteGuard, one, two, field, value, low, sign, sign2, less,
      some2, seen.slot, seen.value, StackReads.foreign seen.slotGap, StackReads.foreign seen.gap,
      Nat.not_le.mpr (by omega : 28 < pat.length + 29)]
    refine ⟨_, .refl, rfl, rfl, rfl, rfl, ?_, ?_, kept.1, kept.2.1⟩
    · rv_spots
    · simp only [Slots, deleteSaved, List.forall_mem_cons]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by simp⟩ <;>
        rv_norm [kept, link]

/-- The empty result and the iterator are set up. -/
theorem deleteSetup (linked : Linked p m) (room : Room p 4096 224 0 sp) (top : r 2 = sp)
    (one : r 24 = script) (two : r 21 = pattern) (access : Span p.readable script 32)
    (gp : r 3 = g 3) (tp : r 4 = g 4) (align : script.toNat % 8 = 0)
    (gap : DisjointRead (sp - BitVec.ofNat 64 4096) 4320 script 32)
    (source : HeapScript m script ptr cap code) (short : code.length < 2 ^ 30) :
    CheckedArrives p ⟨delete + 60, r, m⟩ (fun t => t.pc = delete + 114 ∧
      DeleteLive g t.regs sp script pattern (ptr + word code.length) 0 ∧ t.regs 8 = ptr ∧
      t.regs 27 = ptr ∧ t.regs 22 = word 0 ∧ Changes (spots sp [(0, 16), (64, 40)]) m t.mem ∧
      Slots t.mem sp (deleteArgs sp) ∧ readLE t.mem (sp + 64#64) 8 = ptr ∧
      readLE t.mem (sp + 100#64) 4 = word 0) := by
  have ex := (linked .delete).2
  replace linked := (linked .delete).1
  simp only [Code.base, Code.image] at linked ex
  have a0 := first_access access align 8 (by decide) (by decide)
  have a28 := field_access access align 28#64 4 (by decide) (by decide)
  have g0 : DisjointRead (sp - BitVec.ofNat 64 4096) 4320 script 8 := fun i lt => gap i (by omega)
  have g28 := gap.field 28 4 (by decide)
  have sign := Counts.signed (n := code.length) (by omega)
  rcases source.form with ⟨short, rfl, rfl, field⟩ | ⟨-, block⟩
  · have value := Counts.value (n := code.length) (by omega)
    rv_steps 10 linked ex room [top, one, two, field, StackReads.foreign g28, value, sign,
      shifts (n := code.length) (by omega), Nat.not_lt.mpr short, short]
    refine ⟨_, .refl, rfl, ⟨top, rfl, rfl, ?_, rfl, ?_, rfl, gp, tp⟩, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
    · simpa [put_apply] using two
    · simpa [put_apply] using one
    · rv_spots
    · simp only [Slots, deleteArgs, List.forall_mem_cons]
      refine ⟨?_, ?_, by simp⟩ <;> rv_norm [word]
    · rv_norm [word]
    · rv_norm [word]
      exact X86.StackReads.cleared _ sp 96#64
  · obtain ⟨field, base, -, -, -⟩ := block
    have value := Counts.value (n := code.length + 29) (by omega)
    have low := Counts.low (n := code.length + 29) (by omega)
    have sign3 := Counts.signed (n := code.length + 29) (by omega)
    have less : word (code.length + 29) + 18446744073709551587#64 = word code.length := by
      rw [← Counts.add, BitVec.add_assoc]
      exact BitVec.add_zero _
    rv_steps 9 linked ex room [top, one, two, field, base, StackReads.foreign g28,
      StackReads.foreign g0, value, low, sign, sign3, less,
      (by omega : 28 < code.length + 29), Nat.not_le.mpr (by omega : 28 < code.length + 29)]
    refine ⟨_, .refl, rfl, ⟨top, rfl, rfl, ?_, rfl, ?_, rfl, gp, tp⟩, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
    · simpa [put_apply] using two
    · simpa [put_apply] using one
    · rv_spots
    · simp only [Slots, deleteArgs, List.forall_mem_cons]
      refine ⟨?_, ?_, by simp⟩ <;> rv_norm [word]
    · rv_norm [word]
    · rv_norm [word]
      exact X86.StackReads.cleared _ sp 96#64

/-- The epilogue leaves the memory alone. -/
theorem deleteLeave (code : Linked p m) (room : Room p 4096 224 0 sp) (top : r 2 = sp)
    (seen : GuardSeen p m (sp - BitVec.ofNat 64 4096) 4320 cell guard)
    (saved : Slots m sp (deleteSaved g guard back)) (even : back.toNat % 2 = 0)
    (gp : r 3 = g 3) (tp : r 4 = g 4) :
    CheckedArrives p ⟨delete + 772, r, m⟩ (fun t => t.pc = back ∧ t.regs 2 = sp + 224#64 ∧
      (∀ j ∈ CoreSha.saved, t.regs j = g j) ∧ t.mem = m) := by
  have ex := (code .delete).2
  replace code := (code .delete).1
  simp only [Code.base, Code.image] at code ex
  have s1 := seen.slotRead
  have s2 := seen.read
  simp only [Slots, deleteSaved, List.forall_mem_cons, BitVec.ofNat_eq_ofNat] at saved
  obtain ⟨g0, g27, g26, g25, g24, g23, g22, g21, g20, g19, g18, g9, g8, gb, -⟩ := saved
  rv_steps 1 code ex room [top, deleteGuard, seen.slot, seen.value, g0]
  rv_steps 1 code ex room [top, g27, g26, g25, g24, g23, g22, g21, g20, g19, g18, g9, g8, gb]
  exact ⟨_, .refl, even_link even, rfl, by simp [CoreSha.saved, put_apply, gp, tp], rfl⟩

end BtcLean.Impl.ISA.RV64.CoreSpend
