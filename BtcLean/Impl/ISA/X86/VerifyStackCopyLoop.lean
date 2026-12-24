import BtcLean.Impl.ISA.X86.VerifyStackStored

/-!
  # The x86-64 stack copy for any number of items

  With P2SH the verifier copies the whole stack before the locking script
  runs. Each iteration copies one item and moves both cursors by 24 bytes.

  Checked claims:
  * The loop copies every item with its exact bytes and length.
  * It changes nothing outside the CALL slot and the saved vectors.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.StackBackup

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.RV64.VerifySplitFixture.Flagged (backup)
open BtcLean.Impl.ISA.RV64.VerifySplitFixture.StackBackup (cell area place cell_toNat area_toNat)
open VerifyWitness (sp)

set_option maxRecDepth 65536

open StackItems (Items)

variable {m heap : Memory} {b : State} {src buf : Word} {i n : Nat} {xs : List UInt8}
  {items rest : Items}

/-- The current item of the source vector is followed by the later ones. -/
def Sources (m : Memory) (src : Word) (items : Items) : Prop :=
  ∀ j (hj : j < items.length), SourceItem m (src + word (24 * j)) items[j].1 items[j].2

/-- The iterations for the remaining items, in the order they run. -/
def ViaItems (i : Nat) (src : Word) : Items → State → State → Prop
  | [], s, t => s = t
  | (buf, xs) :: rest, s, t =>
    ∃ u, ViaItem i src buf xs s u ∧ ViaItems (i + 1) (src + 24) rest u t

/-- The saved vectors from this index on hold the given items. -/
def Saves (m : Memory) (i : Nat) (items : Items) : Prop :=
  ∀ j (hj : j < items.length), Output.Holds m (cell (i + j)) (place (i + j) items[j].2)
    (place (i + j) items[j].2 + word items[j].2.length) items[j].2

/-- These iterations change only the CALL slot, their headers and memory
from the first of their payloads on. -/
def Within (m heap : Memory) (i n : Nat) : Prop :=
  ∀ a k, Span (occupied (area i)) a k → DisjointRead (sp + 1864#64) 8 a k →
    (∀ j, i ≤ j → j < i + n → DisjointRead (cell j) 24 a k) → readLE heap a k = readLE m a k

/-- Memory protected in one iteration is protected in all later ones. -/
theorem laterSpan {a : Word} {k : Nat} (legal : i + 1 < 1000)
    (h : Span (occupied (area i)) a k) : Span (occupied (area (i + 1))) a k :=
  h.mono fun x hx => hx.imp_left fun lt => by
    have one := area_toNat (i := i) (by omega)
    have two := area_toNat legal.le
    omega

/-- Later iterations preserve a saved vector. -/
theorem kept_later (holds : Output.Holds m (cell i) (place i xs)
      (place i xs + word xs.length) xs) (bound : xs.length ≤ 520)
    (change : Within m heap (i + 1) n) (limit : i + 1 + n ≤ 1000) (legal : i + 1 < 1000) :
    Output.Holds heap (cell i) (place i xs) (place i xs + word xs.length) xs := by
  have one := cell_toNat (i := i) (by omega)
  have two := area_toNat (i := i) (by omega)
  refine ⟨holds.1.after fun j hj => ?_, fun j hj => ?_⟩
  · refine change _ _ ((headerLive legal (by omega)).field j 8 hj)
      ((linkApart (by omega) (by omega)).field j 8 hj) fun l lo hi => ?_
    have three := cell_toNat (i := l) (by omega)
    exact (separate (by omega) (by omega) (by omega) :
      DisjointRead (cell l) 24 (cell i) 24).field j 8 hj
  have full : xs ≠ [] := fun empty => by rw [empty] at hj; exact Nat.not_lt_zero _ hj
  have eq : place i xs = area i := by rw [place, ite_eq_right full]
  have same : readLE heap (area i + word j) 1 = readLE m (area i + word j) 1 := by
    refine change _ _ ((areaLive legal (Nat.lt_succ_self i) bound).field j 1 (by omega))
      ((linkApart (n := xs.length) (by omega) (by omega)).field j 1 (by omega)) fun l lo hi => ?_
    have three := cell_toNat (i := l) (by omega)
    exact (separate (by omega) (by omega) (by omega) :
      DisjointRead (cell l) 24 (area i) xs.length).field j 1 (by omega)
  have old := holds.2 j hj
  rw [eq] at old ⊢
  rw [← old]
  rw [Btcd.RiscV.readByte, Btcd.RiscV.readByte] at same
  simpa [word, BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) same

/-- The end of a longer vector differs from the end of its first header. -/
private theorem more_after {n : Nat} (pos : 0 < n) (limit : n < 1000) (src : Word) :
    src + word (24 * (n + 1)) ≠ src + 24 := by
  intro eq
  have eq := congrArg BitVec.toNat (add_left_cancel eq)
  rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at eq
  change 24 * (n + 1) = 24 at eq
  omega

private theorem shift (src : Word) (j : Nat) :
    src + 24 + word (24 * j) = src + word (24 * (j + 1)) := by
  rw [BitVec.add_assoc]
  congr 1
  change word 24 + word (24 * j) = _
  rw [word, word, word, ← BitVec.ofNat_add]
  congr 1
  omega

/-- The linked loop copies every remaining item and reaches its exit. -/
theorem copyItems (items : Items) : ∀ {b : State} {i : Nat} {src : Word},
    CopyCode b.mem → Head i src (src + word (24 * items.length)) b → items ≠ [] →
    i + items.length ≤ 1000 → Sources b.mem src items →
    ∃ t, ViaItems i src items b t ∧ t.pc = coreAMD64VerifyScriptBase + 1637 ∧
      (t.fsBase = 0x6000 ∧ Live sp (registers 9) t.regs) ∧ t.regs 14 = backup ∧
      Saves t.mem i items ∧ Within b.mem t.mem i items.length := by
  induction items with
  | nil => exact fun _ _ ne => (ne rfl).elim
  | cons item rest ih =>
    obtain ⟨buf, xs⟩ := item
    intro b i src code head _ limit inputs
    rw [List.length_cons] at limit head
    have legal : i < 1000 := by omega
    have first : SourceItem b.mem src buf xs := by
      have h := inputs 0 (Nat.succ_pos _)
      rwa [show src + word (24 * 0) = src from BitVec.add_zero src] at h
    obtain ⟨u, step, done⟩ := head.copyItem code legal first
    have next := done.pc
    by_cases last : rest = []
    · subst last
      rw [ite_eq_left (by rfl)] at next
      refine ⟨u, ⟨u, step, rfl⟩, next, done.caller, done.slots.2.2, ?_, ?_⟩
      · intro j hj
        obtain rfl : j = 0 := by simpa using hj
        exact done.holds
      exact fun a k span link gap => done.frame a k span link (gap i le_rfl (by simp))
    have pos := List.length_pos_of_ne_nil last
    have ends := more_after pos (by omega) src
    rw [ite_eq_right ends] at next
    have legal' : i + 1 < 1000 := by omega
    have follow : Head (i + 1) (src + 24) (src + 24 + word (24 * rest.length)) u := by
      refine ⟨next, done.caller, done.slots.1, done.slots.2, ?_, by rw [shift]; exact ends⟩
      rw [shift, done.frame.low legal (by decide) (separate (by decide) (by decide) (by decide))]
      exact head.last
    obtain ⟨t, path, atExit, caller, vec, saves, effect⟩ :=
      ih (code.kept legal done.frame) follow last (by omega) (by
        intro j hj
        rw [shift]
        exact (inputs (j + 1) (by simpa using hj)).after fun a n at' =>
          done.frame.pool legal at')
    refine ⟨t, ⟨u, step, path⟩, atExit, caller, vec, ?_, ?_⟩
    · rintro (_ | j) hj
      · exact kept_later done.holds first.bound effect (by omega) legal'
      have h := saves j (by simpa using hj)
      rw [show i + 1 + j = i + (j + 1) by omega] at h
      exact h
    intro a k span link gap
    rw [List.length_cons] at gap
    exact (effect a k (laterSpan legal' span) link fun j lo hi => gap j (by omega) (by omega)).trans
      (done.frame a k span link (gap i le_rfl (by omega)))

end BtcLean.Impl.ISA.X86.Verify.SequencePool.StackBackup
