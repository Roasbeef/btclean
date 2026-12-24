import BtcLean.Impl.ISA.RV64.VerifyStackCopyLoop
import BtcLean.Impl.ISA.RV64.VerifyBackupFills

/-!
  # Ownership of a saved stack of any legal size

  After the copy loop, VerifyScript owns a second vector of vectors. Its
  destructor releases the payloads and then the array, so each of them must
  be a separate allocation above everything that existed before.

  Checked claims:
  * The saved array and payloads are separate allocations for any stack of
    at most 1,000 nonempty items of at most 520 bytes.
  * The two buffer fills before the locking call preserve the saved stack.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.StackBackup

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open VerifyWitness (sp low)
open VerifySequencePool (permissions respond)
open VerifySequenceFixture (live kept)
open Flagged (backup below registers)
open StackItems
open BtcLean.Script (Flags)
open Verify

set_option maxRecDepth 65536

variable {m heap : Memory} {i n k : Nat} {items rest : Items} {a x : Word} {xs : List UInt8}
  {flags : Flags}

/-- Every item is nonempty and within the element limit. -/
def Sized (items : Items) : Prop := ∀ item ∈ items, 0 < item.2.length ∧ item.2.length ≤ 520

/-- The saved items from this index on, with the addresses of the copy. -/
def savedFrom (i : Nat) : Items → Items
  | [] => []
  | (_, xs) :: rest => (area i, xs) :: savedFrom (i + 1) rest

/-- The copy has as many items as the original. -/
theorem savedFrom_length (items : Items) : ∀ i, (savedFrom i items).length = items.length := by
  induction items with
  | nil => exact fun _ => rfl
  | cons item rest ih => exact fun i => congrArg Nat.succ (ih (i + 1))

/-- Each saved item is the original data at its own address. -/
theorem savedFrom_get (items : Items) : ∀ i j (hj : j < items.length),
    (savedFrom i items)[j]'(by rwa [savedFrom_length]) = (area (i + j), items[j].2) := by
  induction items with
  | nil => exact fun _ _ hj => (Nat.not_lt_zero _ hj).elim
  | cons item rest ih =>
    rintro i (_ | j) hj
    · rfl
    have h := ih (i + 1) j (by simpa using hj)
    rw [show i + 1 + j = i + (j + 1) by omega] at h
    exact h

/-- The copy holds the same data in the same order. -/
theorem savedFrom_data (items : Items) : ∀ i,
    (savedFrom i items).map Prod.snd = items.map Prod.snd := by
  induction items with
  | nil => exact fun _ => rfl
  | cons item rest ih => exact fun i => congrArg (item.2 :: ·) (ih (i + 1))

/-- Saved payloads from an index on start at that index's storage. -/
theorem savedFrom_above (items : Items) : ∀ {i}, i + items.length ≤ 1000 → Sized items →
    withItems below (savedFrom i items) x → below x ∨ (area i).toNat ≤ x.toNat := by
  induction items with
  | nil =>
    rintro i _ _ (lo | ⟨_, member, _⟩)
    · exact .inl lo
    exact absurd member List.not_mem_nil
  | cons item rest ih =>
    obtain ⟨_, xs⟩ := item
    intro i limit sized held
    rw [List.length_cons] at limit
    have base := area_toNat (i := i) (by omega)
    rcases held with lo | ⟨entry, member, hit⟩
    · exact .inl lo
    rcases List.mem_cons.mp member with rfl | later
    · have small := (sized _ List.mem_cons_self).2
      dsimp only at hit small
      have fit : (area i).toNat + xs.length ≤ 2 ^ 64 := by omega
      exact .inr (SequencePool.region fit hit).1
    have next := area_toNat (i := i + 1) (by omega)
    rcases ih (by omega) (fun item h => sized item (List.mem_cons_of_mem _ h))
      (.inr ⟨entry, later, hit⟩) with lo | hi
    · exact .inl lo
    exact .inr (by omega)

/-- Every saved payload is a separate allocation in destructor order. -/
theorem savedOwned (items : Items) : ∀ {i}, i + items.length ≤ 1000 → Sized items →
    Owned below permissions.readable permissions.writable (savedFrom i items) := by
  induction items with
  | nil => exact fun _ _ => Owned.nil
  | cons item rest ih =>
    obtain ⟨_, xs⟩ := item
    intro i limit sized
    rw [List.length_cons] at limit
    obtain ⟨pos, small⟩ := sized _ List.mem_cons_self
    dsimp only at pos small
    have tail : Sized rest := fun item h => sized item (List.mem_cons_of_mem _ h)
    have base := area_toNat (i := i) (by omega)
    have next := area_toNat (i := i + 1) (by omega)
    refine ⟨pos, ?_, ih (by omega) tail⟩
    apply SequencePool.space VerifySequencePool.access (by omega) (by omega) (by omega)
    intro x lo hi held
    rcases savedFrom_above rest (by omega) tail held with old | above
    · change x.toNat < 0x4300000 at old
      omega
    omega

/-- The verifier owns a copy of these items at offset 80 of its frame. -/
structure SavedStack (m : Memory) (items : Items) : Prop where
  /-- The vector records its occupied slots and no spare capacity. -/
  header : Output.Header m (sp + 80) backup (cell items.length) (cell items.length)
  /-- The array is separate from earlier allocations and all payloads. -/
  slots : Heap.Fresh (withItems below (savedFrom 0 items)) permissions.readable
    permissions.writable 0 0 backup (24 * items.length)
  /-- The payloads can be released in order. -/
  owned : Owned below permissions.readable permissions.writable (savedFrom 0 items)
  /-- Each vector holds the original bytes with exact capacity. -/
  entries : Contents m backup (savedFrom 0 items)

/-- The installed header and the loop's vectors give the owned copy. -/
theorem savedStack (sized : Sized items) (limit : items.length ≤ 1000)
    (header : Output.Header m (sp + 80) backup (cell items.length) (cell items.length))
    (saves : Saves m 0 items) : SavedStack m items := by
  refine ⟨header, ?_, savedOwned items (by omega) sized, ?_⟩
  · apply SequencePool.space VerifySequencePool.access (by decide)
      (by change 0x4300000 + _ ≤ _; omega) (by decide)
    intro x lo hi held
    have base := area_toNat (i := 0) (by omega)
    change x.toNat < 0x4300000 + _ at hi
    rcases savedFrom_above items (by omega) sized held with old | above
    · exact Nat.not_lt.mpr lo old
    omega
  intro j hj
  rw [savedFrom_length] at hj
  have h := saves j hj
  have pos := (sized _ (List.getElem_mem hj)).1
  rw [Nat.zero_add, place, ite_eq_right (List.ne_nil_of_length_pos pos)] at h
  rw [savedFrom_get items 0 j hj, Nat.zero_add]
  exact h

private theorem lower (span : Span live a n) : Span below a n :=
  span.mono (fun _ h => lt_of_lt_of_le h (by decide : 0x4000000 ≤ backup.toNat))

/-- The two verifier fills preserve the saved header, array and data. -/
theorem SavedStack.written (stack : SavedStack m items)
    (change : Written (registers flags) sp 0xc0ffee m heap) : SavedStack heap items := by
  have frame : Span below sp 720 := lower (kept (by decide))
  have inside : Span below (child sp) 1744 := lower (kept (by decide))
  have err : Span below (registers flags 15) 4 := lower (kept (a := 0x4000) (n := 4) (by decide))
  have outside : ∀ a n, (∀ b k, Span below b k → DisjointRead b k a n) →
      readLE heap a n = readLE m a n :=
    fun a n gap => change.1 a n ⟨gap _ _ frame, gap _ _ inside, fun _ => gap _ _ err⟩
  refine { stack with
    header := ?_
    entries := stack.entries.after (headersOfReads ?_)
      (stack.owned.protectedReads fun a n _ gap => outside a n gap) }
  · have keptWords := change.2.1
    have installed := stack.header
    simp only [Output.Header, BitVec.add_assoc] at installed ⊢
    unfold Keeps at keptWords
    simpa (disch := decide) only [keptWords] using installed
  · intro i k fit
    rw [savedFrom_length] at fit
    exact outside _ _ fun _ _ span => ((stack.slots.apart (prior _ span)).flip).field i k fit

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.StackBackup
