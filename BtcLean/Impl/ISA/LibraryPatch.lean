import BtcLean.Impl.ISA.LibraryCovers

/-!
  # A library with other contracts for some of its calls

  A proof may replace the contract of some functions and leave the others
  alone. The calls of these functions then get their replies from one library
  and all other calls from a second one.

  Checked claims:
  * The combined library covers a contract without such calls if the second
    library does.
  * It also covers a contract that the first library follows for its calls.
  * It covers the first library if the second one covers the calls of the first
    library that it gets.
  * A library that answers only the calls of some contracts covers them.
-/

namespace BtcLean.Impl.ISA

variable {σ : Type} {here pick : σ → Prop} {own base part : Library σ}

/-- The calls in `here` go to `own` and all others to `base`. -/
def Library.patch (here : σ → Prop) (own base : Library σ) : Library σ where
  ready s := here s ∧ own.ready s ∨ ¬here s ∧ base.ready s
  reply s t := (here s → own.reply s t) ∧ (¬here s → base.reply s t)

/-- The library for the calls in `pick`. -/
def Library.only (base : Library σ) (pick : σ → Prop) : Library σ where
  ready s := base.ready s ∧ pick s
  reply := base.reply

/-- Contracts without calls in `here` are covered as before. -/
theorem Library.patch_base (cover : base.Covers part) (apart : ∀ s, part.ready s → ¬here s) :
    (Library.patch here own base).Covers part := by
  intro s ready
  have out := apart s ready
  obtain ⟨admitted, ⟨t, reply⟩, allowed⟩ := cover s ready
  exact ⟨.inr ⟨out, admitted⟩, ⟨t, fun one => absurd one out, fun _ => reply⟩,
    fun t both => allowed t (both.2 out)⟩

/-- A contract stays covered if the own library follows it for the calls that
it gets. -/
theorem Library.patch_shared (cover : base.Covers part)
    (agree : ∀ s, here s → part.ready s →
      own.ready s ∧ (∃ t, own.reply s t) ∧ ∀ t, own.reply s t → part.reply s t) :
    (Library.patch here own base).Covers part := by
  intro s ready
  by_cases one : here s
  · obtain ⟨admitted, ⟨t, reply⟩, allowed⟩ := agree s one ready
    exact ⟨.inl ⟨one, admitted⟩, ⟨t, fun _ => reply, fun out => absurd one out⟩,
      fun t both => allowed t (both.1 one)⟩
  · obtain ⟨admitted, ⟨t, reply⟩, allowed⟩ := cover s ready
    exact ⟨.inr ⟨one, admitted⟩, ⟨t, fun in_ => absurd in_ one, fun _ => reply⟩,
      fun t both => allowed t (both.2 one)⟩

/-- The own contract is covered if `base` covers its other calls. -/
theorem Library.patch_own (live : ∀ s, own.ready s → ∃ t, own.reply s t)
    (cover : base.Covers (own.only fun s => ¬here s)) :
    (Library.patch here own base).Covers own := by
  intro s ready
  by_cases one : here s
  · obtain ⟨t, reply⟩ := live s ready
    exact ⟨.inl ⟨one, ready⟩, ⟨t, fun _ => reply, fun out => absurd one out⟩,
      fun t both => both.1 one⟩
  · obtain ⟨admitted, ⟨t, reply⟩, allowed⟩ := cover s ⟨ready, one⟩
    exact ⟨.inr ⟨one, admitted⟩, ⟨t, fun in_ => absurd in_ one, fun _ => reply⟩,
      fun t both => allowed t (both.2 one)⟩

/-- A library covers a contract also if it answers only calls that include the
ones of the contract. -/
theorem Library.Covers.only (cover : base.Covers part) (sub : ∀ s, part.ready s → pick s) :
    (base.only pick).Covers part := fun s ready =>
  have ⟨admitted, answer⟩ := cover s ready
  ⟨⟨admitted, sub s ready⟩, answer⟩

end BtcLean.Impl.ISA
