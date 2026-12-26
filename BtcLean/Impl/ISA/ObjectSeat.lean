import BtcLean.Impl.ISA.FrameQuad
import BtcLean.Impl.ISA.ObjectFields
import BtcLean.Impl.ISA.TaprootSeat

/-!
  # A routine that fills an object which it allocated

  btcd's newTxSigHashes allocates the object for its result. It calls the
  functions that compute the hashes and copies each hash to the object. Between
  two calls it relies on its frame and on the words that it already wrote.

  Checked claims:
  * A store to the frame, a store to the object and the effect of a callee keep
    the other known words.
-/

namespace BtcLean.Impl.ISA

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Segwit (Fields Holds Avoid)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The frame, and the object of `n` bytes at `o` with the words `known`. -/
structure ObjectSeat (C : GoAssert) (p : Permissions) (H : GoHeap) (a : StackArea) (g : Word)
    (I : Word → Prop) (start : Memory) (area : List (Nat × Nat)) (o : Word) (n : Nat)
    (l known : Fields) (cost : Nat) (m : Memory) : Prop where
  /-- The frame. -/
  locals : GoLocals C p H a g I start start area l cost m
  /-- The object was free at the start, and the routine owns it. -/
  own : GoLocals.Fresh p H a I start m [(o, n)]
  /-- The known words lie in the object. -/
  within : ∀ f ∈ known, f.1 + f.2.1 ≤ n
  /-- Their values. -/
  holds : Holds m o known

namespace ObjectSeat

variable {C : GoAssert} {p : Permissions} {H : GoHeap} {a : StackArea} {g o w w' x b : Word}
  {cost more off k n : Nat} {I : Word → Prop} {start m heap : Memory} {l l' known known' : Fields}
  {rs area : List (Nat × Nat)}

/-- The object. -/
theorem object (h : ObjectSeat C p H a g I start area o n l known cost m) :
    GoOwned p H a I o n m := (h.own _ (List.mem_singleton_self _)).1

/-- Some known words are no longer needed. -/
theorem forget (h : ObjectSeat C p H a g I start area o n l known cost m)
    (sub : ∀ q ∈ l', q ∈ l) (sub' : ∀ q ∈ known', q ∈ known) :
    ObjectSeat C p H a g I start area o n l' known' cost m :=
  ⟨h.locals.forget sub, h.own, fun f mem => h.within f (sub' f mem),
    fun f mem => h.holds f (sub' f mem)⟩

/-- An effect on parts of the frame keeps the object. -/
theorem step (h : ObjectSeat C p H a g I start area o n l known cost m)
    (e : GoEffect p C H a.sp (GoLocals.parts a rs) more m heap) (avoid : Avoid l rs a.top)
    (fits : Within rs area) (inner : ∀ r ∈ rs, r.1 + r.2 ≤ a.top) :
    ObjectSeat C p H a g I start area o n l known (cost + more) heap where
  locals := h.locals.step (os := []) e (fun _ no => by cases no) avoid fits inner
  own r mem := by
    obtain rfl := List.mem_singleton.mp mem
    exact ⟨h.object.after e.grown, (h.own _ (List.mem_singleton_self _)).2⟩
  within := h.within
  holds f mem := (e.read (h.object.safe.field f.1 f.2.1 (h.within f mem))
    ((h.object.parts h.locals.frame inner).field f.1 f.2.1 (h.within f mem))).trans (h.holds f mem)

/-- One store to the frame. -/
theorem save (h : ObjectSeat C p H a g I start area o n l known cost m) (off k : Nat)
    (avoid : Avoid l [(off, k)] a.top) (fits : Within [(off, k)] area) (inner : off + k ≤ a.top)
    (value : readLE (storeLE k m (a.sp + word off) w) (a.sp + word off) k = x) :
    ObjectSeat C p H a g I start area o n ((off, k, x) :: l) known cost
      (storeLE k m (a.sp + word off) w) :=
  { h.step (rs := [(off, k)]) (h.locals.stored off k w inner) avoid fits (by simpa using inner) with
    locals := h.locals.save off k avoid fits inner value }

/-- One store to the object. -/
theorem fill (h : ObjectSeat C p H a g I start area o n l known cost m) (off k : Nat)
    (avoid : Avoid known [(off, k)] n) (inner : off + k ≤ n)
    (value : readLE (storeLE k m (o + word off) w) (o + word off) k = x) :
    ObjectSeat C p H a g I start area o n l ((off, k, x) :: known) cost
      (storeLE k m (o + word off) w) := by
  have filled : Filled o n m known m := ⟨.refl, h.within, h.holds⟩
  have next := filled.store (w := w) (x := x) h.object.read.1 off k avoid inner value
  have grown := (h.object.own (C := C) (rs := [(o, n)]) (List.mem_singleton_self _)
    next.writes).grown
  refine ⟨h.locals.object h.own next.writes, fun r mem => ?_, next.inside, next.holds⟩
  obtain rfl := List.mem_singleton.mp mem
  exact ⟨h.object.after grown, (h.own _ (List.mem_singleton_self _)).2⟩

/-- Sixteen free bytes are two free words. -/
theorem halves {l : Fields} {top : Nat} (avoid : Avoid l [(off, 16)] top)
    (inner : off + 16 ≤ top) :
    Avoid l [(off, 8)] top ∧ Avoid ((off, 8, w) :: l) [(off + 8, 8)] top := by
  have part (q : Nat × Nat × Word) (mem : q ∈ l) := avoid q mem
  constructor
  · intro q mem
    obtain ⟨le, gap⟩ := part q mem
    have gap := gap _ (List.mem_singleton_self _)
    refine ⟨le, fun r one => ?_⟩
    obtain rfl := List.mem_singleton.mp one
    dsimp only at gap ⊢
    omega
  intro q mem
  rcases List.mem_cons.mp mem with rfl | mem
  · refine ⟨by dsimp only; omega, fun r one => ?_⟩
    obtain rfl := List.mem_singleton.mp one
    dsimp only
    omega
  obtain ⟨le, gap⟩ := part q mem
  have gap := gap _ (List.mem_singleton_self _)
  refine ⟨le, fun r one => ?_⟩
  obtain rfl := List.mem_singleton.mp one
  dsimp only at gap ⊢
  omega

/-- A part of an area. -/
theorem half (fits : Within [(off, 16)] area) :
    Within [(off, 8)] area ∧ Within [(off + 8, 8)] area := by
  obtain ⟨q, one, low, high⟩ := fits _ (List.mem_singleton_self _)
  dsimp only at low high
  constructor <;> intro r mem <;> obtain rfl := List.mem_singleton.mp mem <;>
    exact ⟨q, one, by dsimp only; omega, by dsimp only; omega⟩

/-- Two consecutive words of the frame. -/
theorem savePair (h : ObjectSeat C p H a g I start area o n l known cost m) (off : Nat)
    (avoid : Avoid l [(off, 16)] a.top) (fits : Within [(off, 16)] area)
    (inner : off + 16 ≤ a.top) :
    ObjectSeat C p H a g I start area o n ((off, 8, w) :: (off + 8, 8, w') :: l) known cost
      (storeLE 8 (storeLE 8 m (a.sp + word off) w) (a.sp + word (off + 8)) w') := by
  have ⟨low, high⟩ := halves (w := w) avoid inner
  refine ((h.save off 8 low (half fits).1 (by omega) (Scan.read_eight _ _ _)).save (off + 8) 8 high
    (half fits).2 (by omega) (Scan.read_eight _ _ _)).forget (fun q mem => ?_) fun _ h => h
  simp only [List.mem_cons] at mem ⊢
  tauto

/-- Two consecutive words of the object. -/
theorem fillPair (h : ObjectSeat C p H a g I start area o n l known cost m) (off : Nat)
    (avoid : Avoid known [(off, 16)] n) (inner : off + 16 ≤ n) :
    ObjectSeat C p H a g I start area o n l ((off, 8, w) :: (off + 8, 8, w') :: known) cost
      (storeLE 8 (storeLE 8 m (o + word off) w) (o + word (off + 8)) w') := by
  have ⟨low, high⟩ := halves (w := w) avoid inner
  refine ((h.fill off 8 low (by omega) (Scan.read_eight _ _ _)).fill (off + 8) 8 high (by omega)
    (Scan.read_eight _ _ _)).forget (fun _ h => h) fun q mem => ?_
  simp only [List.mem_cons] at mem ⊢
  tauto

end ObjectSeat

end BtcLean.Impl.ISA
