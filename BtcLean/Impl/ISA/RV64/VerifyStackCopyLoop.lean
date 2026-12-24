import BtcLean.Impl.ISA.RV64.VerifyStackItem
import BtcLean.Impl.ISA.Core.StackItems

/-!
  # Copying a whole stack in the RV64 verifier

  The linked loop runs once per item. This module chains the iterations by
  induction on the remaining stack. The saved copy uses one region, so the
  source stack and the verifier's frame are never touched.

  Checked claims:
  * From the loop head, every remaining item is stored in order.
  * The loop leaves at its real exit with all earlier items intact.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.StackBackup

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Scan (Framed)
open VerifyWitness (sp allocate)
open VerifySequencePool (permissions respond)
open Flagged (backup BackupCode BackupItem)
open StackItems (Items)
open Verify

set_option maxRecDepth 65536

variable {r : Nat → Word} {m heap : Memory} {s t : State} {src buf : Word} {i n : Nat}
  {xs : List UInt8} {items rest : Items}

/-- Each item of the original stack is readable below the saved region. -/
def Sources (m : Memory) (src : Word) (items : Items) : Prop :=
  ∀ j (hj : j < items.length), SourceItem m (src + word (24 * j)) items[j].1 items[j].2

/-- The iterations for the remaining items, in the order they run. -/
def ViaItems (i : Nat) : Items → State → State → Prop
  | [], s, t => s = t
  | (buf, xs) :: rest, s, t => ∃ u, ViaItem i buf xs s u ∧ ViaItems (i + 1) rest u t

/-- The saved vectors from this index on hold the given items. -/
def Saves (m : Memory) (i : Nat) (items : Items) : Prop :=
  ∀ j (hj : j < items.length), Output.Holds m (cell (i + j)) (place (i + j) items[j].2)
    (place (i + j) items[j].2 + word items[j].2.length) items[j].2

/-- Memory outside the headers and payloads of these indices is unchanged. -/
def Within (m heap : Memory) (i n : Nat) : Prop :=
  ∀ a k, (∀ j, i ≤ j → j < i + n → DisjointRead (cell j) 24 a k ∧
    DisjointRead (area j) 520 a k) → readLE heap a k = readLE m a k

/-- A read separate from a long interval is separate from a prefix of it. -/
theorem shorter {a b : Word} {k l n : Nat} (gap : DisjointRead a n b k) (le : l ≤ n) :
    DisjointRead a l b k := fun i hi => le_trans le (gap i hi)

/-- Every legal item is at most 520 bytes long. -/
theorem SourceItem.bound (item : SourceItem m src buf xs) : xs.length ≤ 520 := by
  unfold SourceItem at item
  split at item
  · rename_i empty
    rw [empty]
    exact Nat.zero_le _
  exact item.bound

/-- Changes to these items stay in the saved region. -/
theorem Within.framed (change : Within m heap i n) (limit : i + n ≤ 1000) :
    Framed m heap backup regionSize := by
  intro a k gap
  refine change a k fun j _ hj => ⟨?_, ?_⟩
  · exact gap.storeField (24 * j) 24 (by unfold regionSize; omega)
  exact gap.storeField (24000 + 528 * j) 520 (by unfold regionSize; omega)

/-- Later iterations preserve a saved vector. -/
theorem kept_later (holds : Output.Holds m (cell i) (place i xs)
      (place i xs + word xs.length) xs) (bound : xs.length ≤ 520)
    (change : Within m heap (i + 1) n) (limit : i + 1 + n ≤ 1000) :
    Output.Holds heap (cell i) (place i xs) (place i xs + word xs.length) xs := by
  refine ⟨holds.1.after fun j hj => ?_, fun j hj => ?_⟩
  · refine change _ _ fun l lo hi => ⟨?_, ?_⟩
    · exact ((cellApart (n := 0) (k := 0) (by omega) (by omega) (by decide)).2.1
        (by omega)).field j 8 hj
    exact ((cellApart (n := 520) (k := 0) (by omega) (by omega) (by decide)).1).field j 8 hj
  have full : xs ≠ [] := fun empty => by rw [empty] at hj; exact Nat.not_lt_zero _ hj
  have eq : place i xs = area i := by rw [place, ite_eq_right full]
  have same : readLE heap (area i + word j) 1 = readLE m (area i + word j) 1 := by
    refine change _ _ fun l lo hi => ⟨?_, ?_⟩
    · exact ((cellApart (n := 0) (by omega) (by omega) (by decide)).2.2.2 bound).field j 1
        (by omega)
    exact ((cellApart (by omega) (by omega) (by decide)).2.2.1 (by omega) bound).field j 1
      (by omega)
  have old := holds.2 j hj
  rw [eq] at old ⊢
  rw [← old]
  rw [readByte, readByte] at same
  simpa [word, BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) same

/-- The linked loop copies every remaining item and reaches its exit. -/
theorem copyItems (items : Items) : ∀ {s : State} {i : Nat} {src : Word},
    BackupCode s.mem → s.pc = coreRV64VerifyScriptBase + 834 → Live r sp 0x6028 s.regs →
    items ≠ [] → i + items.length ≤ 1000 → s.regs 21 = cell i → s.regs 22 = src →
    s.regs 27 = src + word (24 * items.length) → Sources s.mem src items →
    ∃ t, ViaItems i items s t ∧ t.pc = coreRV64VerifyScriptBase + 956 ∧
      Live r sp 0x6028 t.regs ∧ t.regs 18 = s.regs 18 ∧ t.regs 26 = s.regs 26 ∧
      Saves t.mem i items ∧ Within s.mem t.mem i items.length := by
  induction items with
  | nil => exact fun _ _ _ ne => (ne rfl).elim
  | cons item rest ih =>
    obtain ⟨buf, xs⟩ := item
    intro s i src code pc live _ limit dst source stop inputs
    rw [List.length_cons] at limit stop
    have first : SourceItem s.mem src buf xs := by
      have h := inputs 0 (Nat.succ_pos _)
      rwa [show src + word (24 * 0) = src from BitVec.add_zero src] at h
    have bound := first.bound
    obtain ⟨u, step, done⟩ := copyItem code pc live (by omega) dst source first
    have one : Within s.mem u.mem i 1 := by
      intro a k gap
      obtain ⟨head, data⟩ := gap i le_rfl (by omega)
      exact done.frame a k head (shorter data bound)
    have change := one.framed (by omega)
    have next := done.pc
    rw [stop] at next
    by_cases last : rest = []
    · subst last
      rw [ite_eq_left (by rfl)] at next
      refine ⟨u, ⟨u, step, rfl⟩, next, done.live, done.same.1, done.same.2.1, ?_, one⟩
      intro j hj
      obtain rfl : j = 0 := by simpa using hj
      exact done.holds
    have pos := List.length_pos_of_ne_nil last
    have more : ¬src + word (24 * (rest.length + 1)) = src + 24 := by
      intro eq
      have eq := congrArg BitVec.toNat (add_left_cancel eq)
      rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at eq
      change 24 * (rest.length + 1) = 24 at eq
      omega
    rw [ite_eq_right more] at next
    have shift : ∀ j, src + 24 + word (24 * j) = src + word (24 * (j + 1)) := by
      intro j
      rw [BitVec.add_assoc]
      congr 1
      change word 24 + word (24 * j) = _
      rw [word, word, word, ← BitVec.ofNat_add]
      congr 1
      omega
    obtain ⟨t, path, atExit, held, witness, main, saves, effect⟩ :=
      ih (i := i + 1) (src := src + 24) (code_stored code change) next done.live last (by omega)
        done.next.1 done.next.2 (by rw [done.same.2.2, stop, shift]) (by
          intro j hj
          rw [shift]
          exact (inputs (j + 1) (by simpa using hj)).stored change)
    refine ⟨t, ⟨u, step, path⟩, atExit, held, witness.trans done.same.1,
      main.trans done.same.2.1, ?_, ?_⟩
    · rintro (_ | j) hj
      · exact kept_later done.holds bound effect (by omega)
      have h := saves j (by simpa using hj)
      rw [show i + 1 + j = i + (j + 1) by omega] at h
      exact h
    intro a k gap
    rw [List.length_cons] at gap
    exact (effect a k fun j lo hi => gap j (by omega) (by omega)).trans
      (one a k fun j lo hi => gap j lo (by omega))

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.StackBackup
