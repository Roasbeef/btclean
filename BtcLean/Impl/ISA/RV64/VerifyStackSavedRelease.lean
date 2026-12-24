import BtcLean.Impl.ISA.RV64.VerifyStackSaved
import BtcLean.Impl.ISA.RV64.VerifyBackupReleases

/-!
  # Releasing a saved stack of any legal size

  With P2SH enabled the verifier holds a copy of the unlocked stack. After
  its verdict it releases every copied payload in order and then the array.

  Checked claims:
  * Each payload is released once, with its own size.
  * The array is released last, and the verdict and memory survive.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.StackBackup

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.SpendImages
open VerifyWitness (sp)
open VerifySequencePool (permissions respond)
open VerifySequenceFixture (live)
open StackItems (Items Contents Owned)
open Verify
open Flagged (backup resumeDelete)

set_option maxRecDepth 65536

variable {s t : State} {r : Nat → Word} {verdict slot size last : Word} {items : Items}

/-- The payloads are released in order at the destructor's one call site. -/
def PayloadsDeleted : Items → State → State → Prop
  | [], s, t => t = s
  | (ptr, bytes) :: rest, s, t => ∃ a,
      ViaDelete permissions live respond coreRV64VerifyScriptBase sp 402 ptr
        (word bytes.length) s a ∧ PayloadsDeleted rest a t

/-- The saved payloads and then their array are released. -/
def SavedDeleted (items : Items) (s t : State) : Prop :=
  ∃ a, PayloadsDeleted (savedFrom 0 items) s a ∧
    ViaDelete permissions live respond coreRV64VerifyScriptBase sp 424 backup
      (word (24 * items.length)) a t

/-- A nonzero distance separates the cursor from the end. -/
theorem short_ne {n : Nat} (pos : 0 < n) (small : n < 2 ^ 64) : slot ≠ slot + word n := by
  intro eq
  have zero : word n = 0 := by
    have := congrArg (· - slot) eq
    simpa [BitVec.add_comm slot] using this.symm
  have := congrArg BitVec.toNat zero
  simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small] at this
  simp at this
  omega

/-- From the return of one release, the loop releases all later payloads. -/
theorem releaseRest (items : Items) : ∀ {s slot},
    Cleanup permissions live coreRV64VerifyScriptBase sp 0x6028 0xc0ffee r s.mem →
    s.pc = coreRV64VerifyScriptBase + 402 →
    Cursors r sp 0x6028 verdict backup last size s.regs → s.regs 8 = slot →
    last = slot + 24 + word (24 * items.length) → items.length ≤ 1000 →
    Span permissions.readable (slot + 24) (24 * items.length) → (slot + 24).toNat % 8 = 0 →
    Contents s.mem (slot + 24) items → (∀ item ∈ items, item.1 ≠ 0) →
    ∃ t, PayloadsDeleted items s t ∧ t.pc = coreRV64VerifyScriptBase + 402 ∧
      Cursors r sp 0x6028 verdict backup last size t.regs ∧ t.regs 8 + 24 = last ∧
      t.mem = s.mem := by
  induction items with
  | nil =>
    intro s slot _ pc state cur stop _ _ _ _ _
    refine ⟨s, rfl, pc, state, ?_, rfl⟩
    rw [cur, stop]
    simp [word]
  | cons item rest ih =>
    obtain ⟨ptr, bytes⟩ := item
    intro s slot env pc state cur stop limit read aligned entries nonzero
    rw [List.length_cons] at limit stop read
    obtain ⟨loc, rs, m⟩ := s
    dsimp only at pc env state cur entries
    subst loc
    have first := entries.head
    have more : slot + 24 ≠ last := by
      rw [stop]
      exact short_ne (by omega) (by omega)
    have here : Span permissions.readable (slot + 24) 24 := by
      simpa using read.field 0 24 (by omega)
    obtain ⟨a, path, args, next, item⟩ :=
      dropSavedNext env.code.1 state cur more here aligned first.1.1 first.1.2.2
        (nonzero _ List.mem_cons_self) env.code.2.1
    have one := resumeDelete env path args next.1.1 (nonzero _ List.mem_cons_self)
    have shift : slot + 24 + word (24 * (rest.length + 1)) =
        slot + 24 + 24 + word (24 * rest.length) := by
      rw [show 24 * (rest.length + 1) = 24 + 24 * rest.length by omega, word,
        BitVec.ofNat_add, ← BitVec.add_assoc]
      rfl
    have fit := read.1
    obtain ⟨t, tail, done⟩ := ih (s := ⟨coreRV64VerifyScriptBase + 402, a.regs, m⟩) env rfl next
      item (stop.trans shift) (by omega)
      (by simpa using read.field 24 (24 * rest.length) (by omega))
      (by
        have : (slot + 24 + 24).toNat = ((slot + 24).toNat + 24) % 2 ^ 64 := BitVec.toNat_add ..
        omega)
      entries.tail fun item h => nonzero item (List.mem_cons_of_mem _ h)
    exact ⟨t, ⟨_, one, tail⟩, done⟩

/-- The destructor releases the whole copy and continues at the main stack. -/
theorem SavedStack.release (copy : SavedStack s.mem items) (nonempty : items ≠ [])
    (limit : items.length ≤ 1000)
    (env : Cleanup permissions live coreRV64VerifyScriptBase sp 0x6028 0xc0ffee r s.mem)
    (pc : s.pc = coreRV64VerifyScriptBase + 380)
    (state : Cursors r sp 0x6028 verdict backup (cell items.length)
      (word (24 * items.length)) s.regs) :
    ∃ t, SavedDeleted items s t ∧ t.pc = coreRV64VerifyScriptBase + 424 ∧
      Leaving r sp 0x6028 verdict t.regs ∧ t.mem = s.mem := by
  obtain ⟨item, rest, rfl⟩ := List.exists_cons_of_ne_nil nonempty
  obtain ⟨old, bytes⟩ := item
  rw [List.length_cons] at limit state
  have read : Span permissions.readable backup (24 * (rest.length + 1)) := copy.slots.1.2.1
  have nonzero : ∀ item ∈ savedFrom 0 ((old, bytes) :: rest), item.1 ≠ 0 :=
    fun _ member => (copy.owned.fresh member).1.1
  obtain ⟨loc, rs, m⟩ := s
  dsimp only at pc copy env state
  subst loc
  have first := copy.entries.head
  have start : Span permissions.readable backup 24 := by
    simpa using read.field 0 24 (by omega)
  have stop : cell (rest.length + 1) = backup + 24 + word (24 * rest.length) := by
    rw [cell, show 24 * (rest.length + 1) = 24 + 24 * rest.length by omega, word,
      BitVec.ofNat_add, ← BitVec.add_assoc]
    rfl
  obtain ⟨a, path, args, next, at'⟩ :=
    dropSavedFirst env.code.1 state (short_ne (by omega) (by omega)) start (by decide)
      first.1.1 first.1.2.2 (nonzero _ List.mem_cons_self) env.code.2.1
  have one := resumeDelete env path args next.1.1 (nonzero _ List.mem_cons_self)
  obtain ⟨⟨loc, rs, m'⟩, tail, pc', cur, last, same⟩ :=
    releaseRest (savedFrom 1 rest) (s := ⟨coreRV64VerifyScriptBase + 402, a.regs, m⟩) env rfl next
      at' (by rw [savedFrom_length]; exact stop) (by rw [savedFrom_length]; omega)
      (by rw [savedFrom_length]; exact read.field 24 (24 * rest.length) (by omega)) (by decide)
      copy.entries.tail fun item h => nonzero item (List.mem_cons_of_mem _ h)
  dsimp only at pc' cur last same
  subst loc m'
  rw [← last] at cur
  obtain ⟨c, final, array, leave⟩ :=
    dropSavedArray env.code.1 cur rfl (by decide) env.code.2.1
  have three := resumeDelete env final array leave.1 (by decide)
  exact ⟨_, ⟨_, ⟨_, one, tail⟩, three⟩, rfl, leave, rfl⟩

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.StackBackup
