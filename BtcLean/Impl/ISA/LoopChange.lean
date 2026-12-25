import BtcLean.Impl.ISA.LoopKept

/-!
  # The change of memory that one opcode of btcd may cause

  An opcode writes some of the cells and leaves the others alone. The proof of
  the loop needs the untouched cells back.

  Checked claims:
  * The inputs keep their values.
  * A cell that the opcode does not list keeps all of its bytes.
  * The words that only the loop changes keep their bytes too.
  * The routine still owns every cell.
-/

namespace BtcLean.Impl.ISA.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (Context ExecState)

variable {p : Permissions} {H : GoHeap} {a : StackArea} {g conds x : Word} {I J : Word → Prop}
  {ctx : Context} {pl : Place} {room cost : Nat} {st : ExecState} {start m heap : Memory}
  {changed : List (Word × Nat)}

/-- The cells of an opcode are pairwise apart, also in the other order. -/
theorem Holds.cell_apart (h : Holds p H a I ctx pl conds room st m) {i k : Nat}
    (hi : i < (cells pl conds room ctx.sigVersion).length)
    (hk : k < (cells pl conds room ctx.sigVersion).length) (ne : i ≠ k) :
    Apart (cells pl conds room ctx.sigVersion)[i] (cells pl conds room ctx.sigVersion)[k] := by
  have pairs := List.pairwise_iff_getElem.mp h.apart
  rcases Nat.lt_or_gt_of_ne ne with lt | gt
  · exact pairs i k hi hk lt
  · exact (pairs k i hk hi gt).symm

/-- A cell does not wrap around. -/
theorem Holds.cell_fits (h : Holds p H a I ctx pl conds room st m) {i : Nat}
    (hi : i < (cells pl conds room ctx.sigVersion).length) :
    (cells pl conds room ctx.sigVersion)[i].1.toNat +
      (cells pl conds room ctx.sigVersion)[i].2 ≤ 2 ^ 64 :=
  (h.owned _ (List.getElem_mem hi)).read.1

/-- A cell that is apart from the listed ones keeps its bytes. -/
theorem Holds.untouched (h : Holds p H a I ctx pl conds room st m)
    (f : GoFrame p H a g I start m) (top : 48 ≤ a.top)
    (spent : GoSpent H a.sp (slots a.sp :: changed) cost m heap) {i : Nat}
    (hi : i < (cells pl conds room ctx.sigVersion).length)
    (away : ∀ r ∈ changed, Apart (cells pl conds room ctx.sigVersion)[i] r) :
    ∀ x, Hits (cells pl conds room ctx.sigVersion)[i] x → heap x = m x := by
  intro x hit
  have own := h.owned _ (List.getElem_mem hi)
  obtain ⟨o, lt, rfl⟩ := hit.offset
  refine spent.kept _ (own.safe.2 o lt) fun r mem => ?_
  rcases List.mem_cons.mp mem with rfl | mem
  · exact f.held.off_high (own.off.2 o lt) (by change 8 + 40 ≤ a.top; omega)
  · by_contra! inside
    exact away r mem _ hit inside

/-- A cell keeps its bytes if the opcode lists only other cells. The list `C`
has the numbers of the cells that the opcode may change. -/
theorem Holds.others (h : Holds p H a I ctx pl conds room st m)
    (f : GoFrame p H a g I start m) (top : 48 ≤ a.top)
    (spent : GoSpent H a.sp (slots a.sp :: changed) cost m heap) (C : List Nat)
    (listed : ∀ r ∈ changed, ∃ k ∈ C, (cells pl conds room ctx.sigVersion)[k]? = some r)
    {i : Nat} {q : Word × Nat} (at_ : (cells pl conds room ctx.sigVersion)[i]? = some q)
    (ne : i ∉ C) : (∀ x, Hits q x → heap x = m x) ∧ q.1.toNat + q.2 ≤ 2 ^ 64 := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp at_
  refine ⟨h.untouched f top spent hi fun r mem => ?_, h.cell_fits hi⟩
  obtain ⟨k, own, eq⟩ := listed r mem
  obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp eq
  exact h.cell_apart hi hk fun same => ne (same ▸ own)

/-- The inputs keep their values, and the inputs grow. -/
theorem Holds.inputs (h : Holds p H a I ctx pl conds room st m)
    (f : GoFrame p H a g I start m) (top : 48 ≤ a.top)
    (spent : GoSpent H a.sp (slots a.sp :: cells pl conds room ctx.sigVersion) cost m heap) :
    ∀ x, I x → (I x ∨ J x) ∧ heap x = m x := by
  refine fun x mem => ⟨.inl mem, spent.kept x (f.safe x mem) fun r one => ?_⟩
  rcases List.mem_cons.mp one with rfl | one
  · exact f.held.off_high (f.off x mem) (by change 8 + 40 ≤ a.top; omega)
  · exact (h.owned r one).apart x mem

/-- The words that only the loop changes keep their bytes. -/
theorem Holds.quiet (h : Holds p H a I ctx pl conds room st m)
    (f : GoFrame p H a g I start m) (top : 48 ≤ a.top)
    (spent : GoSpent H a.sp (slots a.sp :: cells pl conds room ctx.sigVersion) cost m heap) :
    ∀ r ∈ stillWords pl.vm, ∀ x, Hits r x → heap x = m x := by
  intro r mem x hit
  have own := h.still r mem
  obtain ⟨o, lt, rfl⟩ := hit.offset
  refine spent.kept _ (own.safe.2 o lt) fun q other => ?_
  rcases List.mem_cons.mp other with rfl | other
  · exact f.held.off_high (own.off.2 o lt) (by change 8 + 40 ≤ a.top; omega)
  · by_contra! inside
    exact h.clear r mem q other _ hit inside

/-- What an opcode leaves alone. The new inputs were not in use before. -/
theorem Holds.calm (h : Holds p H a I ctx pl conds room st m)
    (f : GoFrame p H a g I start m) (top : 48 ≤ a.top)
    (spent : GoSpent H a.sp (slots a.sp :: cells pl conds room ctx.sigVersion) cost m heap)
    (fresh : ∀ x, J x → ¬H.live m x) : Calm p H a I (fun x => I x ∨ J x) pl.vm m heap :=
  ⟨h.inputs f top spent, fun r mem =>
    ⟨owned_joined (h.still r mem) spent.grown fresh, h.quiet f top spent r mem⟩⟩

end BtcLean.Impl.ISA.Loop
