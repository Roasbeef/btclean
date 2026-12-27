import BtcLean.Impl.ISA.RV64.Chain.Coins.AccessCoin
import BtcLean.Impl.ISA.RV64.Chain.InputSigOps.Saved

/-!
# A function that asks a coin view many times

Between two calls the function knows its frame and the view. The view had the
ranges `F` when the function started. Now it has the ranges `F'`.

Checked claims:

* `Viewing.access`: the state after a call that may change the view.
* `Viewing.beside`: the state after a call that leaves the view alone.
* `Viewing.site`: the arguments of a call for one coin.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {V : CoinView p H} {cell v : Word}
  {r : Nat → Word} {coins : UtxoSet} {S : Word × Nat} {F F' F'' T : List (Word × Nat)}
  {spent k : Nat} {m heap out : Memory}

/-- The frame of the function and the view at `v`. The function uses the stack `S`. -/
structure Viewing (V : CoinView p H) (lib : Library) (cell : Word) (r : Nat → Word)
    (S : Word × Nat) (v : Word) (coins : UtxoSet) (F : List (Word × Nat)) (m : Memory)
    (spent : Nat) (F' : List (Word × Nat)) (heap : Memory) : Prop where
  /-- The frame is a part of the stack. -/
  frame : Part (r 2 - 104#64, 104) S
  /-- The stack was in use at the start. -/
  taken : H.Owned m S.1 S.2
  /-- It was apart from the view. -/
  off : ∀ f ∈ F, Apart f S
  /-- The frame. -/
  saved : InputSaved p lib cell r heap
  /-- So far only the view, the stack and new blocks have changed. -/
  step : Through H F [S] spent m heap
  /-- Fixed bytes have their old values. -/
  same : Frozen p m heap
  /-- The ranges of the view. -/
  grown : Grown H m F F'
  /-- The view. -/
  view : V.holds v coins F' heap

/-- The stack is apart from the view. -/
theorem Viewing.away (h : Viewing V lib cell r S v coins F m spent F' heap) :
    ∀ f ∈ F', Apart f S := h.grown.apart (a := S.1) (n := S.2) h.taken h.off

/-- The stack is in use. -/
theorem Viewing.mine (h : Viewing V lib cell r S v coins F m spent F' heap) :
    H.Owned heap S.1 S.2 := h.step.owned h.taken h.off

/-- A call that may change the view. -/
theorem Viewing.access (h : Viewing V lib cell r S v coins F m spent F' heap)
    (step : Through H F' T k heap out) (same : Frozen p heap out) (grown : Grown H heap F' F'')
    (view : V.holds v coins F'' out)
    (parts : ∀ q ∈ T, Part q S ∧ Apart q (r 2 - 104#64, 104)) :
    Viewing V lib cell r S v coins F m (spent + k) F'' out where
  frame := h.frame
  taken := h.taken
  off := h.off
  saved := h.saved.copied same (step.copy (taken_part h.mine h.frame) fun q mem => by
    rcases List.mem_append.mp mem with mem | mem
    · exact (h.away q mem).mono_right h.frame
    · exact (parts q mem).2)
  step := h.step.join step h.grown fun q mem =>
    .inl ⟨S, List.mem_append_right _ (.head _), (parts q mem).1⟩
  same := h.same.trans same
  grown := h.grown.trans h.step grown
  view := view

/-- A call that leaves the view alone. -/
theorem Viewing.beside (h : Viewing V lib cell r S v coins F m spent F' heap)
    (step : Since H [] T k heap out) (same : Frozen p heap out)
    (parts : ∀ q ∈ T, Part q S ∧ Apart q (r 2 - 104#64, 104)) :
    Viewing V lib cell r S v coins F m (spent + k) F' out :=
  h.access step.beside same .refl (V.after h.view step same fun q mem f inside =>
    ((h.away f inside).mono_right (parts q (by simpa using mem)).1).symm) parts

/-- A larger number of requests. -/
theorem Viewing.less (h : Viewing V lib cell r S v coins F m spent F' heap) (le : spent ≤ k) :
    Viewing V lib cell r S v coins F m k F' heap := { h with step := h.step.less le }

/-- Room at the start is room now. -/
theorem Viewing.room {total : Nat} (h : Viewing V lib cell r S v coins F m spent F' heap)
    (all : ∃ k, H.room m (k + total)) (few : spent + k ≤ total) : ∃ k', H.room heap (k' + k) := by
  obtain ⟨k', all⟩ := all
  refine ⟨k', h.step.room _ (room_fewer (n := total - (spent + k)) ?_)⟩
  rwa [show k' + k + spent + (total - (spent + k)) = k' + total by omega]

/-- The arguments of a call for one coin. -/
theorem Viewing.site {total : Nat} {w : Nat → Word} {o : OutPoint}
    (h : Viewing V lib cell r S v coins F m spent F' heap)
    (stack : Owned p.readable p.writable 16 (w 2 - 65536#64, 65536))
    (part : Part (w 2 - 65536#64, 65536) S) (link : (w 1).toNat % 2 = 0) (w10 : w 10 = v)
    (point : OutPointAt p (w 11) o heap) (fixed : Fixed p.writable (w 11, 36))
    (all : ∃ k, H.room m (k + total)) (few : spent + V.cost ≤ total) :
    CoinSite V w coins F' o heap where
  link := link
  stack := stack
  taken := taken_part h.mine part
  off f mem := (h.away f mem).mono_right part
  view := w10 ▸ h.view
  point := point
  still := .inl fixed
  room := h.room all few

end BtcLean.Impl.ISA.RV64.Chain
