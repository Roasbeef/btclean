import BtcLean.Impl.ISA.RV64.BufferStage

/-!
  # Shared memory next to the frame of a Go routine on RV64

  A routine that holds a lock reads memory which other goroutines may change
  later. Its own stores go to its frame, so they do not change that memory.

  Checked claims:
  * A store to the frame keeps every byte outside of it.
  * Known words that avoid a range avoid each part of it, also together with
    further words that do.
-/

namespace BtcLean.Impl.ISA.RV64.Buffer.Stage

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.Method (Layout)
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {H : GoHeap} {L : Layout} {rs : List (Word × Nat)}
  {sp g w x base pc : Word} {depth cost : Nat} {I P : Word → Prop} {start first m m0 : Memory}
  {l : Fields} {code : Array (BitVec 8)} {r : Nat → Word} {post : State → Prop}

/-- A byte outside the frame lies outside each part of it. -/
theorem outside (b : Stage p H L rs sp g depth I start first l cost m) {a : Word}
    (far : L.top ≤ (a - sp).toNat) {off k : Nat} (fits : off + k ≤ L.top) :
    k ≤ (a - (sp + word off)).toNat := by
  have top := (b.kept.frame.held.base b.kept.frame.held.write).1
  have bound := a.isLt
  have base := sp.isLt
  dsimp only at top
  rw [word, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [BitVec.toNat_sub] at far
  omega

/-- Known words that avoid a range avoid each part of it. -/
theorem _root_.BtcLean.Impl.ISA.Segwit.Avoid.inner {o n top : Nat} (h : Avoid l [(o, n)] top)
    (off k : Nat) (fits : o ≤ off ∧ off + k ≤ o + n := by decide) : Avoid l [(off, k)] top :=
  fun q mem => by
    have := (h q mem).2 _ (List.mem_singleton_self _)
    refine ⟨(h q mem).1, fun r one => ?_⟩
    obtain rfl := List.mem_singleton.mp one
    dsimp only at this ⊢
    omega

/-- A further known word avoids the range as well. -/
theorem _root_.BtcLean.Impl.ISA.Segwit.Avoid.cons {q : Nat × Nat × Word} {o n top : Nat}
    (h : q.1 + q.2.1 ≤ top ∧ o + n ≤ top ∧ (o + n ≤ q.1 ∨ q.1 + q.2.1 ≤ o))
    (k : Avoid l [(o, n)] top) : Avoid (q :: l) [(o, n)] top :=
  List.forall_mem_cons.mpr ⟨⟨h.1, List.forall_mem_singleton.mpr h.2⟩, k⟩

/-- The routine stores a word to its frame and continues with its code in
place. Bytes outside the frame keep their values. -/
theorem keep (b : Stage p H L rs sp g depth I start first l cost m)
    (text : Linked p I start (base, code)) (off k : Nat) (avoid : Avoid l [(off, k)] L.top)
    (fits : L.Fits off k ∧ off % k = 0 ∧ k ∣ 8 ∧ 0 < k)
    (value : ∀ q, readLE (storeLE k q (sp + word off) w) (sp + word off) k = x)
    (far : ∀ a, P a → L.top ≤ (a - sp).toNat) (same : ∀ a, P a → m a = m0 a)
    (run : ∀ q, Stage p H L rs sp g depth I start first ((off, k, x) :: l) cost q →
      (∀ a, P a → q a = m0 a) → Mapped base code q → CheckedArrives p ⟨pc, r, q⟩ post) :
    DataAccess p.writable (sp + word off) k ∧
      CheckedArrives p ⟨pc, r, storeLE k m (sp + word off) w⟩ post := by
  have next := b.stored off k avoid fits.1 (value m)
  have change : Changes [(sp + word off, k)] m (storeLE k m (sp + word off) w) :=
    .store (off := 0) (List.mem_singleton_self _) (by omega) (BitVec.add_zero _).symm _ _
  refine ⟨⟨b.kept.lined off k fits.1.inside fits.2.1 fits.2.2.1 fits.2.2.2,
    b.kept.frame.held.high b.kept.frame.held.write fits.1.inside⟩,
    run _ next (fun a one => (change a fun q mem => ?_).trans (same a one))
      (text.now next.kept.frame)⟩
  obtain rfl := List.mem_singleton.mp mem
  exact b.outside (far a one) fits.1.inside

end BtcLean.Impl.ISA.RV64.Buffer.Stage

namespace BtcLean.Impl.ISA.RV64.Buffer

open BtcLean.Impl.Btcd.RiscV (Word readLE)
open BtcLean.Impl.ISA.RV64.Method (Kept Runs)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- `avoid% h off` is the fact that the known words avoid the eight bytes at the
offset `off`. The listed words are compared one by one, and `h` covers the
rest of the list. -/
macro (name := avoidWord) "avoid% " h:ident off:num : term =>
  `((by
    repeat refine Segwit.Avoid.cons (of_decide_eq_true rfl) ?_
    exact Segwit.Avoid.inner $h $off 8))

/-- `desk_enter code b text run F K back l` does the same as `desk_open` for a
routine whose argument slots hold the known words `l`. -/
macro (name := deskEnter) "desk_enter " code:ident b:ident text:ident run:ident F:num K:num
    back:ident l:term:max : tactic =>
  `(tactic| (
    have low := (Kept.guard (k := $K) (Stage.kept $b) (by decide) (by decide)).1
    rv_step $text:ident $run:ident [Runs.thread $run]
    refine ⟨⟨(GoFrame.guard (Kept.frame (Stage.kept $b))).1,
      (GoFrame.guard (Kept.frame (Stage.kept $b))).2.1⟩, ?_⟩
    have pass : decide ((readLE _ (_ + 16) 8).toNat < (_ + word $K : Word).toNat) = true :=
      decide_eq_true low
    erw [ite_eq_left pass]
    clear low pass
    have down : (word $F + -$F : Word) = 0 := by decide
    rv_step $text:ident $run:ident [$back:term, down]
    refine Stage.saveLink $b $code (of_decide_eq_true rfl) (by decide) fun _ $b $text => ?_
    rv_step $text:ident $run:ident [$back:term, down]
    refine Stage.saveLink (Stage.forget (l' := $l) $b fun _ mem => .tail _ mem) $code
      (of_decide_eq_true rfl) (by decide) fun _ $b $text => ?_
    clear down))

end BtcLean.Impl.ISA.RV64.Buffer
