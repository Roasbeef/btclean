import BtcLean.Impl.ISA.RV64.Chain.Coins.CallSite

/-!
# The memory of a function that asks a coin view

The view had the ranges `F` when the function started. Now it has the ranges `F'`.
Everything else that has changed is in the stack of the function or in new blocks.

Checked claims:

* `Watching.start`: the state before the first call.
* `Watching.access`: the state after a call that may change the view.
* `Watching.beside`: the state after a call that leaves the view alone.
* `Watching.copy`: the frame of the function keeps its bytes during a call.
* `Watching.site`: the arguments of a call for one coin.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

variable {p : Permissions} {H : Heap (Data p)} {V : CoinView p H} {v : Word}
  {r : Nat → Word} {coins coins' : UtxoSet} {S Q : Word × Nat} {F F' F'' T : List (Word × Nat)}
  {spent k : Nat} {m heap out : Memory}

/-- The view at `v` stands for `coins`. The function uses the stack `S`. -/
structure Watching (V : CoinView p H) (S : Word × Nat) (v : Word) (coins : UtxoSet)
    (F : List (Word × Nat)) (m : Memory) (spent : Nat) (F' : List (Word × Nat))
    (heap : Memory) : Prop where
  /-- The stack was in use at the start. -/
  taken : H.Owned m S.1 S.2
  /-- It was apart from the view. -/
  off : ∀ f ∈ F, Apart f S
  /-- So far only the view, the stack and new blocks have changed. -/
  step : Through H F [S] spent m heap
  /-- Fixed bytes have their old values. -/
  same : Frozen p m heap
  /-- The ranges of the view. -/
  grown : Grown H m F F'
  /-- The view. -/
  view : V.holds v coins F' heap

/-- The function has stored its frame `Q`. -/
theorem Watching.start (taken : H.Owned m S.1 S.2) (off : ∀ f ∈ F, Apart f S)
    (view : V.holds v coins F m) (stores : Changes [Q] m heap) (still : Frozen p m heap)
    (part : Part Q S) : Watching V S v coins F m 0 F heap := by
  have own : H.Owned m Q.1 Q.2 := taken_part taken part
  have step := Since.changes (H := H) stores (by simpa using own)
  exact ⟨taken, off, (step.parts (T := [S]) (by simpa using part)).beside, still, .refl,
    V.after view step still (by simpa using fun a n mem => ((off (a, n) mem).mono_right part).symm)⟩

/-- The stack is apart from the view. -/
theorem Watching.away (h : Watching V S v coins F m spent F' heap) : ∀ f ∈ F', Apart f S :=
  h.grown.apart (a := S.1) (n := S.2) h.taken h.off

/-- The stack is in use. -/
theorem Watching.mine (h : Watching V S v coins F m spent F' heap) : H.Owned heap S.1 S.2 :=
  h.step.owned h.taken h.off

/-- A call that may change the view. -/
theorem Watching.access (h : Watching V S v coins F m spent F' heap)
    (step : Through H F' T k heap out) (same : Frozen p heap out) (grown : Grown H heap F' F'')
    (view : V.holds v coins' F'' out) (parts : ∀ q ∈ T, Part q S) :
    Watching V S v coins' F m (spent + k) F'' out where
  taken := h.taken
  off := h.off
  step := h.step.join step h.grown fun q mem =>
    .inl ⟨S, List.mem_append_right _ (.head _), parts q mem⟩
  same := h.same.trans same
  grown := h.grown.trans h.step grown
  view := view

/-- The bytes `Q` of the stack stay when the call uses other bytes. -/
theorem Watching.copy (h : Watching V S v coins F m spent F' heap)
    (step : Through H F' T k heap out) (part : Part Q S) (parts : ∀ q ∈ T, Apart q Q) :
    Copy heap out Q.1 Q.1 Q.2 :=
  step.copy (taken_part h.mine part) fun q mem => by
    rcases List.mem_append.mp mem with mem | mem
    · exact (h.away q mem).mono_right part
    · exact parts q mem

/-- A call that leaves the view alone. -/
theorem Watching.beside (h : Watching V S v coins F m spent F' heap)
    (step : Since H [] T k heap out) (same : Frozen p heap out) (parts : ∀ q ∈ T, Part q S) :
    Watching V S v coins F m (spent + k) F' out :=
  h.access step.beside same .refl (V.after h.view step same fun q mem f inside =>
    ((h.away f inside).mono_right (parts q (by simpa using mem))).symm) parts

/-- A larger number of requests. -/
theorem Watching.less (h : Watching V S v coins F m spent F' heap) (le : spent ≤ k) :
    Watching V S v coins F m k F' heap := { h with step := h.step.less le }

/-- Room at the start is room now. -/
theorem Watching.room {total : Nat} (h : Watching V S v coins F m spent F' heap)
    (all : ∃ k, H.room m (k + total)) (few : spent + k ≤ total) : ∃ k', H.room heap (k' + k) := by
  obtain ⟨k', all⟩ := all
  refine ⟨k', h.step.room _ (room_fewer (n := total - (spent + k)) ?_)⟩
  rwa [show k' + k + spent + (total - (spent + k)) = k' + total by omega]

/-- The arguments of a call for one coin. -/
theorem Watching.site {total n : Nat} {w : Nat → Word} {o : OutPoint}
    (h : Watching V S v coins F m spent F' heap)
    (stack : Owned p.readable p.writable 16 (w 2 - BitVec.ofNat 64 n, n))
    (part : Part (w 2 - BitVec.ofNat 64 n, n) S) (link : (w 1).toNat % 2 = 0) (w10 : w 10 = v)
    (point : OutPointAt p (w 11) o heap) (fixed : Fixed p.writable (w 11, 36))
    (all : ∃ k, H.room m (k + total)) (few : spent + V.cost ≤ total) :
    CoinSite V n w coins F' o heap where
  link := link
  stack := stack
  taken := taken_part h.mine part
  off f mem := (h.away f mem).mono_right part
  view := w10 ▸ h.view
  point := point
  still := .inl fixed
  room := h.room all few

end BtcLean.Impl.ISA.RV64.Chain
