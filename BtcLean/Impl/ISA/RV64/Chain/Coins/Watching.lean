import BtcLean.Impl.ISA.RV64.Chain.Coins.CallSite

/-!
# The memory of a function that asks a coin view

The view had the ranges `F` when the function started. Now it has the ranges `F'`.
Everything else that has changed is in the stack of the function or in new blocks.

Checked claims:

* `Watching.start`: the state before the first call.
* `Watching.access`: the state after a call that may change the view.
* `Watching.beside`: the state after a call that leaves the view alone.
* `Watching.absorb`: the view takes over blocks of the function.
* `Watching.release`: the function returns blocks of its own.
* `Watching.copy`: the frame of the function keeps its bytes during a call.
* `Watching.site`: the arguments of a call for one coin.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

variable {p : Permissions} {H : Heap (Data p)} {missing haveCoin v : Word}
  {V : ViewModel missing haveCoin p H}
  {r : Nat → Word} {coins coins' : UtxoSet} {S Q : Word × Nat} {F F' F'' T : List (Word × Nat)}
  {R : Memory → Nat → Prop} {spent k : Nat} {m heap out : Memory}

/-- The view at `v` stands for `coins`. The function uses the stack `S`. -/
structure Watching (V : ViewModel missing haveCoin p H) (S : Word × Nat) (v : Word)
    (coins : UtxoSet) (F : List (Word × Nat)) (m : Memory) (spent : Nat)
    (F' : List (Word × Nat)) (heap : Memory) : Prop where
  /-- The stack was in use at the start. -/
  taken : H.Owned m S.1 S.2
  /-- It was apart from the view. -/
  off : ∀ f ∈ F, Apart f S
  /-- So far only the view, the stack and new blocks have changed. -/
  step : Through H (V.room v) F [S] spent m heap
  /-- Fixed bytes have their old values. -/
  same : Frozen p m heap
  /-- The ranges of the view. -/
  grown : Spread H m F F'
  /-- The view. -/
  view : V.holds v coins F' heap

/-- The function has stored its frame `Q`. -/
theorem Watching.start (taken : H.Owned m S.1 S.2) (off : ∀ f ∈ F, Apart f S)
    (view : V.holds v coins F m) (stores : Changes [Q] m heap) (still : Frozen p m heap)
    (part : Part Q S) : Watching V S v coins F m 0 F heap := by
  have own : H.Owned m Q.1 Q.2 := taken_part taken part
  have step := Since.changes (H := H) stores (by simpa using own)
  have clear : ∀ q ∈ [] ++ [Q], ∀ f ∈ F, Apart q f := by
    simpa using fun a n mem => ((off (a, n) mem).mono_right part).symm
  exact ⟨taken, off, (step.parts (T := [S]) (by simpa using part)).beside
    (V.room_after view step still (by simp) clear), still, .refl,
    V.after view step still (by simp) clear⟩

/-- The stack is apart from the view. -/
theorem Watching.away (h : Watching V S v coins F m spent F' heap) : ∀ f ∈ F', Apart f S :=
  h.grown.apart (a := S.1) (n := S.2) h.taken h.off

/-- The stack is in use. -/
theorem Watching.mine (h : Watching V S v coins F m spent F' heap) : H.Owned heap S.1 S.2 :=
  h.step.owned h.taken h.off

/-- A call that may change the view. -/
theorem Watching.access (h : Watching V S v coins F m spent F' heap)
    (step : Through H (V.room v) F' T k heap out) (same : Frozen p heap out)
    (grown : Spread H heap F' F'')
    (view : V.holds v coins' F'' out) (parts : ∀ q ∈ T, Part q S) :
    Watching V S v coins' F m (spent + k) F'' out where
  taken := h.taken
  off := h.off
  step := h.step.join step h.grown fun q mem =>
    .inl ⟨S, List.mem_append_right _ (.head _), parts q mem⟩
  same := h.same.trans same
  grown := h.grown.trans h.step grown
  view := view

/-- Blocks that are not in use now are new, or the view has returned their bytes. -/
theorem Watching.fresh {B : List (Word × Nat)} (h : Watching V S v coins F m spent F' heap)
    (new : ∀ b ∈ B, Unused H heap b) : Spread H m F B := fun x own out =>
  outside_iff.mpr fun b mem hit => new b mem x hit (h.step.used x own out)

/-- A call that takes over the blocks `B` of the caller, which were not in use at the
start. -/
theorem Watching.absorb {B : List (Word × Nat)} (h : Watching V S v coins F m spent F' heap)
    (fresh : Spread H m F B) (step : Through H (V.room v) (F' ++ B) T k heap out)
    (same : Frozen p heap out) (grown : Spread H heap (F' ++ B) F'')
    (view : V.holds v coins' F'' out) (parts : ∀ q ∈ T, Part q S) :
    Watching V S v coins' F m (spent + k) F'' out := by
  have more : Spread H m F (F' ++ B) := fun x own out => outside_iff.mpr fun q mem hit => by
    rcases List.mem_append.mp mem with mem | mem
    · exact outside_iff.mp (h.grown x own out) q mem hit
    · exact outside_iff.mp (fresh x own out) q mem hit
  exact ⟨h.taken, h.off, h.step.join step more fun q mem =>
    .inl ⟨S, List.mem_append_right _ (.head _), parts q mem⟩, h.same.trans same,
    more.trans h.step grown, view⟩

/-- The program returns blocks that were not in use at the start. -/
theorem Watching.release {B : List (Word × Nat)} (h : Watching V S v coins F m spent F' heap)
    (fresh : Spread H m F B) (some : ∀ b ∈ B, 0 < b.2)
    (off : ∀ b ∈ B, ∀ f ∈ F', Apart f b) (step : Since H B T k heap out)
    (same : Frozen p heap out) (parts : ∀ q ∈ T, Part q S) :
    Watching V S v coins F m (spent + k) F' out := by
  have clear : ∀ q ∈ B ++ T, ∀ f ∈ F', Apart q f := fun q mem f inside => by
    rcases List.mem_append.mp mem with mem | mem
    · exact (off q mem f inside).symm
    · exact ((h.away f inside).mono_right (parts q mem)).symm
  exact h.absorb fresh (step.through (fun g mem => ⟨g, List.mem_append_right _ mem, .refl⟩) some
    (V.room_after h.view step same some clear)) same (fun x _ out => outside_iff.mpr fun q mem =>
      outside_iff.mp out q (List.mem_append_left _ mem)) (V.after h.view step same some clear) parts

/-- The bytes `Q` of the stack stay when the call uses other bytes. -/
theorem Watching.copy (h : Watching V S v coins F m spent F' heap)
    (step : Through H R F' T k heap out) (part : Part Q S) (parts : ∀ q ∈ T, Apart q Q) :
    Copy heap out Q.1 Q.1 Q.2 :=
  step.copy (taken_part h.mine part) fun q mem => by
    rcases List.mem_append.mp mem with mem | mem
    · exact (h.away q mem).mono_right part
    · exact parts q mem

/-- A call that leaves the view alone. -/
theorem Watching.beside (h : Watching V S v coins F m spent F' heap)
    (step : Since H [] T k heap out) (same : Frozen p heap out) (parts : ∀ q ∈ T, Part q S) :
    Watching V S v coins F m (spent + k) F' out := by
  have clear : ∀ q ∈ [] ++ T, ∀ f ∈ F', Apart q f := fun q mem f inside =>
    ((h.away f inside).mono_right (parts q (by simpa using mem))).symm
  exact h.access (step.beside (V.room_after h.view step same (by simp) clear)) same .refl
    (V.after h.view step same (by simp) clear) parts

/-- A larger number of requests. -/
theorem Watching.less (h : Watching V S v coins F m spent F' heap) (le : spent ≤ k) :
    Watching V S v coins F m k F' heap := { h with step := h.step.less (fun _ => V.room_less) le }

/-- Room at the start is room now. -/
theorem Watching.room {total : Nat} (h : Watching V S v coins F m spent F' heap)
    (all : ∃ k, V.room v m (k + total)) (few : spent + k ≤ total) : ∃ k', V.room v heap
    (k' + k) := by
  obtain ⟨k', all⟩ := all
  refine ⟨k', h.step.room _ (rooms_fewer (fun _ => V.room_less) (n := total - (spent + k)) ?_)⟩
  rwa [show k' + k + spent + (total - (spent + k)) = k' + total by omega]

/-- The arguments of a call for one coin. -/
theorem Watching.site {V : CoinView p H} {total n : Nat} {w : Nat → Word} {o : OutPoint}
    (h : Watching V S v coins F m spent F' heap)
    (stack : Owned p.readable p.writable 16 (w 2 - BitVec.ofNat 64 n, n))
    (part : Part (w 2 - BitVec.ofNat 64 n, n) S) (link : (w 1).toNat % 2 = 0) (w10 : w 10 = v)
    (point : OutPointAt p (w 11) o heap) (fixed : Fixed p.writable (w 11, 36))
    (all : ∃ k, V.room v m (k + total)) (few : spent + V.cost ≤ total) :
    CoinSite V n w coins F' o heap where
  link := link
  stack := stack
  taken := taken_part h.mine part
  off f mem := (h.away f mem).mono_right part
  view := w10 ▸ h.view
  point := point
  still := .inl fixed
  room := w10 ▸ h.room all few

end BtcLean.Impl.ISA.RV64.Chain
