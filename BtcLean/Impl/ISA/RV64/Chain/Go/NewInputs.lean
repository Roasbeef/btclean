import BtcLean.Impl.ISA.RV64.Chain.Go.Freeze
import BtcLean.Impl.ISA.RV64.Chain.Go.Keep
import BtcLean.Impl.ISA.RV64.Chain.Go.PoolCall

/-!
  # New inputs of the rest of a function

  Checked claims:
  * `Extends.trans`: inputs can grow twice.
  * `NewInputs.nil`, `NewInputs.keep`: no new inputs, and new objects as inputs.
  * `NewInputs.trans`: new objects can become inputs twice.
  * `NewInputs.fresh`: the new inputs are new at the end, too.
  * `NewInputs.away`: no range that the rest may write meets them.
  * `NewInputs.last`: at the end they still have their values.
-/

namespace BtcLean.Impl.ISA.RV64.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic

/-- The inputs `S'` are those of `S` and the ranges `N`, which were not in use in the memory
`m`. -/
structure NewInputs (G : Program) (m : Memory) (S S' : Given) (N : List (Word × Nat)) : Prop where
  /-- No input is lost. -/
  more : Extends S S'
  /-- There are no others. -/
  only : ∀ x, S'.I x → S.I x ∨ ∃ r ∈ N, Hits r x
  /-- The ranges are inputs. -/
  own : ∀ r ∈ N, Within S'.I r
  /-- They were not in use. -/
  new : ∀ r ∈ N, ∀ x, Hits r x → G.p.writable x ∧ ¬G.heap.records x ∧ ¬G.heap.live m x

variable {G : Program} {S S' S₂ : Given} {m m₁ heap : Memory} {N : List (Word × Nat)}
  {r : Word × Nat}

/-- Inputs can grow twice. -/
theorem Extends.trans (h : Extends S S') (h' : Extends S' S₂) : Extends S S₂ :=
  ⟨fun x own => h'.sub x (h.sub x own), fun x own =>
    (h'.same x (h.sub x own)).trans (h.same x own)⟩

/-- The rest has the same inputs. -/
theorem NewInputs.nil : NewInputs G m S S [] :=
  ⟨⟨fun _ => id, fun _ _ => rfl⟩, fun _ => .inl, fun _ mem => (nomatch mem),
    fun _ mem => (nomatch mem)⟩

/-- New objects become inputs. -/
theorem NewInputs.keep (more : Extends S (S.keep m₁ N)) (fresh : ∀ r ∈ N, Fresh G m m₁ [] r) :
    NewInputs G m S (S.keep m₁ N) N :=
  ⟨more, fun _ => id, fun r mem _ hit => .inr ⟨r, mem, hit⟩, fun r mem x hit =>
    ⟨(fresh r mem x hit).1, (fresh r mem x hit).2.1, fun use => by
      obtain ⟨_, none, _⟩ := (fresh r mem x hit).2.2.2 use
      cases none⟩⟩

/-- New objects can become inputs twice. -/
theorem NewInputs.trans {N' : List (Word × Nat)} (h : NewInputs G m S S' N)
    (h' : NewInputs G m₁ S' S₂ N') (live : ∀ x, G.heap.live m x → G.heap.live m₁ x) :
    NewInputs G m S S₂ (N ++ N') where
  more := h.more.trans h'.more
  only x own := (h'.only x own).elim
    (fun own => (h.only x own).imp_right fun ⟨r, mem, hit⟩ => ⟨r, List.mem_append_left _ mem, hit⟩)
    fun ⟨r, mem, hit⟩ => .inr ⟨r, List.mem_append_right _ mem, hit⟩
  own r mem := (List.mem_append.mp mem).elim (fun mem => h'.more.within (h.own r mem)) (h'.own r)
  new r mem := (List.mem_append.mp mem).elim (h.new r) fun mem x hit =>
    ⟨(h'.new r mem x hit).1, (h'.new r mem x hit).2.1, fun use =>
      (h'.new r mem x hit).2.2 (live x use)⟩

/-- The new inputs are new at the end. -/
theorem NewInputs.fresh (h : NewInputs G m S S' N) (world : World G S' heap) :
    ∀ r ∈ N, Fresh G m heap [] r := fun r mem x hit =>
  ⟨(h.new r mem x hit).1, (h.new r mem x hit).2.1, world.live x (h.own r mem x hit),
    fun use => absurd use (h.new r mem x hit).2.2⟩

/-- What the rest may write does not meet them. -/
theorem NewInputs.away (h : NewInputs G m S S' N) (able : Able G S' r) : Away r N :=
  fun u mem x hit other => (able x hit).2.2 (h.own u mem x other)

/-- They have their values at the end. -/
theorem NewInputs.last (h : NewInputs G m S S' N) (still : Still S'.I S'.start heap) :
    Extends S' (S.keep heap N) :=
  ⟨h.only, still⟩

end BtcLean.Impl.ISA.RV64.Go
