import BtcLean.Impl.ISA.X86.Chain.SetFrame

/-!
  # The facts during the walk through a set of outpoints in Core on x86-64

  Checked claims:
  * `Walking.call`: the facts survive a call that changes only the stack below the frame.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Frozen)
open BtcLean.Impl.ISA.RV64.Chain (Shape SetAt Since Holds Planted fixed_copy taken_part changes_copy
  changes_frozen)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The facts that every step of the walk keeps. -/
structure Walking (p : Permissions) (H : Heap (UserData p)) (fs h : Word) (t : Shape)
    (key : Word → OutPoint) (k : OutPoint) (r : Nat → Word) (m1 m : Memory) (u : Nat → Word)
    (heap : Memory) : Prop where
  /-- The frame. -/
  saved : InsertSaved p fs r m heap
  /-- The registers. -/
  regs : InsertRegs h r u
  /-- The changes. -/
  step : Since H [] [(r 4 - 4184#64, 4184)] 0 m heap
  /-- Read-only bytes are the same. -/
  later : Frozen (user p) m heap
  /-- The set. -/
  set : SetAt (user p) H h t key m1 heap
  /-- The outpoint. -/
  holds : Holds (r 6) k heap

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {m1 m mid heap : Memory}
  {r u : Nat → Word} {fs h x : Word} {t s : Shape} {key : Word → OutPoint} {k : OutPoint}
  {R : List (Word × Nat)} {c : Nat}

/-- A call that changes only the stack below the frame leaves the nodes alone. -/
theorem Walking.copies (walk : Walking p H fs h t key k r m1 m u mid)
    (site : InsertSite p H h t key k R c r m1 m)
    (changes : Changes [(r 4 - 4184#64, 4112)] mid heap) :
    ∀ x ∈ t.list, Copy mid heap x x 72 := fun x mem => by
  have stack := site.stack
  exact changes_copy changes (by simpa using (walk.set.gap site.stackTaken mem).mono (by region))

/-- And a subtree. -/
theorem Walking.child {o : Word} (walk : Walking p H fs h t key k r m1 m u mid)
    (site : InsertSite p H h t key k R c r m1 m)
    (changes : Changes [(r 4 - 4184#64, 4112)] mid heap) (mem : x ∈ t.list)
    (at_ : o = 16#64 ∨ o = 24#64) (part : ∀ y ∈ s.list, y ∈ t.list)
    (tree : Planted mid s (readLE mid (x + o) 8) x) : Planted heap s (readLE heap (x + o) 8) x := by
  have copies := walk.copies site changes
  have here := copies x mem
  rw [show readLE heap (x + o) 8 = readLE mid (x + o) 8 by rcases at_ with rfl | rfl <;> x_fact]
  exact tree.copied fun y inside i lt => copies y (part y inside) i (by omega)

/-- And it keeps the facts. -/
theorem Walking.call {w : Nat → Word} (walk : Walking p H fs h t key k r m1 m u mid)
    (host : Host p lib fs) (site : InsertSite p H h t key k R c r m1 m) (regs : InsertRegs h r w)
    (changes : Changes [(r 4 - 4184#64, 4112)] mid heap) :
    Walking p H fs h t key k r m1 m w heap := by
  obtain ⟨saved, _, step, later, set, holds⟩ := walk
  have stackTaken := site.stackTaken
  have own := site.stack
  have low : Part (r 4 - 4184#64, 4112) (r 4 - 4184#64, 4192) := by region
  have same : Frozen (user p) mid heap := changes_frozen changes (by simpa using by region)
  have part : H.Owned mid (r 4 - 4184#64) 4112 :=
    taken_part (step.owned (site.before.owned stackTaken)) low
  have last : Since H [] [(r 4 - 4184#64, 4112)] 0 mid heap :=
    .changes changes (by simpa using part)
  refine ⟨saved.copied host same (changes_copy changes (by simpa using by region)), regs,
    step.before last (by simpa using by region), later.trans same, ?_, ?_⟩
  · exact set.since (step.owned (site.before.owned set.taken)) last
      (by simpa using taken_part stackTaken low) (by simpa using site.gap.mono low)
  · exact holds.copied (fixed_copy same site.given.fixed)

end BtcLean.Impl.ISA.X86.Chain
