import BtcLean.Impl.ISA.RV64.Chain.ByteLibrary
import BtcLean.Impl.ISA.RV64.Chain.Drive.DriveSearch

/-!
  # Core's `ActivateBestChain` on RV64 compares the block of the caller with the candidate

  The caller may pass a block. If it is the block of the best candidate, the step gets it. Else the
  step gets a null pointer and reads the block from a file. The program compares the two hashes.
  The proof does not say which pointer the step gets.

  Checked claims:
  * `DriveHashed.since` and `DriveHashed.wrote`: the facts `DriveHashed` stay after a step inside
    the function and after a call that writes a hash.

  The proof of the comparison itself is not finished. `DriveHashes.unfinished.txt` has its state.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open CoreSha (saved)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {σ : Type} {P : DrivePlace}
  {M : DriveModel σ} {cell verdict : Word} {s t : σ} {r q o k : Nat → Word}
  {m heap out fin : Memory} {S : List (Word × Nat)} {c : Nat} {goal : State → Prop}

/-- The words of the frame that the comparison writes: the address of the list, the flag, the null
pointer and the two hashes. -/
def hashWords (r : Nat → Word) : List (Word × Nat) :=
  [(r 2 - 992#64, 8), (r 2 - 905#64, 1), (r 2 - 784#64, 16), (r 2 - 632#64, 64)]

/-- The facts after the comparison. -/
structure DriveHashed (p : Permissions) (lib : Library) (H : Heap (Data p)) (P : DrivePlace)
    (M : DriveModel σ) (verdict cell : Word) (r : Nat → Word) (m : Memory) (s : σ)
    (q : Nat → Word) (heap : Memory) (t : σ) (o : Nat → Word) (out : Memory) : Prop where
  /-- The facts of both loops. -/
  run : DriveRun p lib H P M verdict cell r m s o out t
  /-- The registers. -/
  regs : Keeps saved o q
  /-- The node. -/
  holds : M.holds t [] out
  /-- No block has failed. -/
  flag : readLE out (r 2 - 905#64) 1 = 0#64
  /-- Other ranges keep their bytes. -/
  copy : ∀ a n, H.Owned heap a n → Outer (M.parts t) (a, n) →
    Apart (r 2 - 2098160#64, 2097152) (a, n) → Outer (hashWords r) (a, n) → Copy heap out a a n
  /-- Ranges outside the node stay in use. -/
  owned : ∀ a n, H.Owned heap a n → Outer (M.parts t) (a, n) → H.Owned out a n

/-- The ranges of `hashWords` are scratch ranges. -/
theorem hashWords_scratch : ∀ x ∈ hashWords r, ∃ y ∈ driveScratch r, Part x y := by
  simp only [hashWords, driveScratch, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, exists_eq_or_imp, exists_eq_left]
  exact ⟨.inr (.inl .refl), .inr (.inr (.inr (.inr (.inl (by region))))),
    .inr (.inr (.inr (.inr (.inr (by region))))), .inr (.inr (.inr (.inr (.inr (by region)))))⟩

/-- A step inside the function. -/
theorem DriveHashed.since (calls : DriveCalls p lib H P M verdict)
    (h : DriveHashed p lib H P M verdict cell r m s q heap t o out)
    (step : Since H [] S c out fin) (same : Frozen p out fin)
    (inside : ∀ x ∈ S, Part x (r 2 - 2098160#64, 2097152) ∨ ∃ y ∈ hashWords r, Part x y)
    (zero : readLE fin (r 2 - 905#64) 1 = 0#64)
    (top : k 2 = o 2) (regs : Keeps saved k o) :
    DriveHashed p lib H P M verdict cell r m s q heap t k fin := by
  have wide : ∀ x ∈ S, ∃ y ∈ driveScratch r, Part x y := fun x mem => by
    rcases inside x mem with low | ⟨y, other, part⟩
    · exact ⟨_, .head _, low⟩
    · obtain ⟨z, last, more⟩ := hashWords_scratch y other
      exact ⟨z, last, fun a hit => more a (part a hit)⟩
  have small : ∀ y ∈ driveScratch r, Part y (driveWhole r) := by
    simp only [driveScratch, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨by region, by region, by region, by region, by region, by region⟩
  refine ⟨h.run.since step same wide top (regs 18 (by decide)) (regs 21 (by decide))
    (regs 25 (by decide)) (by rw [regs 22 (by decide)]; exact h.run.cached),
    fun n mem => (regs n mem).trans (h.regs n mem), ?_, zero, fun a n own gap low words => ?_,
    fun a n own gap => step.owned (h.owned a n own gap)⟩
  · refine calls.settles h.holds step.keeps same fun x mem y other => ?_
    obtain ⟨z, last, part⟩ := wide x (by simpa using mem)
    exact (h.run.clear y other).mono_right fun a hit => small z last a (part a hit)
  · refine copy_trans (step.copy (h.owned a n own gap) fun x mem => ?_)
      (h.copy a n own gap low words)
    rcases inside x mem with part | ⟨y, other, part⟩
    · exact low.mono part
    · exact (words y other).mono part

/-- A call that writes one of the two hashes. -/
theorem DriveHashed.wrote {d : Word}
    (h : DriveHashed p lib H P M verdict cell r m s q heap t o out) (same : Frozen p out fin)
    (at_ : Part (d, 32) (r 2 - 632#64, 64)) (held : M.holds t [] fin)
    (copy : ∀ a n, H.Owned out a n →
      Outer ((r 2 - 2098160#64, 2097152) :: ([] ++ [(d, 32)] ++ M.parts t)) (a, n) →
        Copy out fin a a n)
    (owned : ∀ a n, H.Owned out a n → Outer ([] ++ M.parts t) (a, n) → H.Owned fin a n)
    (top : k 2 = o 2) (regs : Keeps saved k o) :
    DriveHashed p lib H P M verdict cell r m s q heap t k fin := by
  have flag : Part (r 2 - 905#64, 1) (driveWhole r) := by region
  have far : Apart (r 2 - 632#64, 64) (r 2 - 905#64, 1) := by region
  refine ⟨h.run.call same .refl copy owned (List.forall_mem_singleton.mpr
      ⟨(r 2 - 880#64, 760), by simp [driveScratch], fun a hit => ?_⟩) (by simp) top
      (regs 18 (by decide)) (regs 21 (by decide)) (regs 25 (by decide))
      (by rw [regs 22 (by decide)]; exact h.run.cached),
    fun n mem => (regs n mem).trans (h.regs n mem), held, ?_, fun a n own gap low words => ?_,
    fun a n own gap => owned a n (h.owned a n own gap) gap⟩
  · exact (by region : Part (r 2 - 632#64, 64) (r 2 - 880#64, 760)) a (at_ a hit)
  · refine (read_copied (copy _ 1 (used_part h.run.used flag) (List.forall_mem_cons.mpr
      ⟨by region, List.forall_mem_cons.mpr ⟨far.mono at_, fun x mem =>
        (h.run.clear x mem).mono_right flag⟩⟩))).trans h.flag
  · refine copy_trans (copy a n (h.owned a n own gap) (List.forall_mem_cons.mpr
      ⟨low, List.forall_mem_cons.mpr ⟨(words _ ?_).mono at_, gap⟩⟩)) (h.copy a n own gap low words)
    simp only [hashWords, List.mem_cons, true_or, or_true]

end BtcLean.Impl.ISA.RV64.Chain
