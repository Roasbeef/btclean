import BtcLean.Impl.ISA.GoOwned
import BtcLean.Impl.ISA.X86.SegwitSeat

/-!
  # The frame of calcWitnessSignatureHashRaw on x86-64

  The function opens a frame of 128 bytes. Its eight argument registers go to
  the slots of the caller, which start behind the return address.

  Checked claims:
  * A store to a slot keeps the known words of the other slots.
-/

namespace BtcLean.Impl.ISA.X86.SegwitHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Segwit

/-- The bytes that the function may write: its frame and the argument slots.
The frame pointer of the caller and the return address lie
between the fields and the slots. -/
def area (sp : Word) : List (Word × Nat) := [(sp, 128), (sp + 136, 64)]

/-- The function between two calls. -/
structure Kept (p : Permissions) (H : GoHeap) (sp g : Word) (depth : Nat) (I : Word → Prop)
    (start first : Memory) (l : Fields) (cost : Nat) (m : Memory) : Prop where
  /-- The frame is available, and the inputs are unchanged. -/
  frame : GoFrame p H ⟨sp, depth, 200⟩ g I start m
  /-- The changes since the entry. -/
  effect : GoEffect p writerAssert H sp (area sp) cost first m
  /-- The known words of the frame. -/
  holds : Holds m sp l
  /-- The known words lie in the frame. -/
  inside : ∀ q ∈ l, q.1 + q.2.1 ≤ 200
  /-- The cache of the assertion is valid. -/
  cached : writerAssert.Cached p H m

namespace Kept

variable {p : Permissions} {H : GoHeap} {sp g w x pc : Word} {depth cost more off k : Nat}
  {I : Word → Prop} {start first m heap : Memory} {l l' : Fields} {r : Nat → Word}
  {f : Flags} {fs : Word}
  {post : State → Prop} {rs : List (Nat × Nat)}

/-- An effect on listed ranges of the frame. -/
theorem step (h : Kept p H sp g depth I start first l cost m)
    (e : GoEffect p writerAssert H sp (rs.map fun r => (sp + word r.1, r.2)) more m heap)
    (avoid : Avoid l rs 200) (fits : ∀ r ∈ rs, r.1 + r.2 ≤ 128 ∨ 136 ≤ r.1 ∧ r.1 + r.2 ≤ 200) :
    Kept p H sp g depth I start first l (cost + more) heap where
  frame := h.frame.after e fun y mem r one => by
    obtain ⟨q, inner, rfl⟩ := List.mem_map.mp one
    exact h.frame.spare (by have := fits q inner; dsimp only; omega) y mem
  effect := h.effect.trans (e.mono fun r one => by
    obtain ⟨q, inner, rfl⟩ := List.mem_map.mp one
    rcases fits q inner with low | ⟨low, high⟩
    · exact ⟨(sp, 128), .head _, q.1, rfl, low⟩
    refine ⟨(sp + 136, 64), .tail _ (.head _), q.1 - 136, ?_, by dsimp only; omega⟩
    dsimp only
    rw [BitVec.add_assoc]
    refine congrArg (sp + ·) (BitVec.eq_of_toNat_eq ?_)
    rw [word, word, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    change _ = (136 + _) % _
    omega)
  holds q mem := (e.read (h.frame.slot (h.inside q mem)) fun r one => by
    obtain ⟨r, inner, rfl⟩ := List.mem_map.mp one
    exact h.frame.clear ((avoid q mem).2 r inner).2 (h.inside q mem)
      (by have := fits r inner; dsimp only; omega)).trans (h.holds q mem)
  inside := h.inside
  cached := e.cached h.cached

/-- A write to an object that was free at the start. -/
theorem object {o : Word} {n : Nat} (h : Kept p H sp g depth I start first l cost m)
    (own : GoOwned p H ⟨sp, depth, 200⟩ I o n m) (free : ∀ i, i < n → ¬H.live first (o + word i))
    (writes : Changes [(o, n)] m heap) : Kept p H sp g depth I start first l cost heap := by
  have e : GoEffect p writerAssert H sp [(o, n)] 0 m heap :=
    own.own (List.mem_singleton_self _) writes
  exact {
    frame := h.frame.after e fun y mem r one => by
      obtain rfl := List.mem_singleton.mp one
      exact own.apart y mem
    effect := h.effect.fresh free writes
    holds := fun q mem => (e.read (h.frame.slot (h.inside q mem))
      (.single (own.frame h.frame (h.inside q mem)).flip)).trans (h.holds q mem)
    inside := h.inside
    cached := e.cached h.cached }

/-- Some known words are no longer needed. -/
theorem forget (h : Kept p H sp g depth I start first l cost m) (sub : ∀ q ∈ l', q ∈ l) :
    Kept p H sp g depth I start first l' cost m :=
  { h with
    holds := fun q mem => h.holds q (sub q mem)
    inside := fun q mem => h.inside q (sub q mem) }

/-- One store to the frame. -/
theorem save (h : Kept p H sp g depth I start first l cost m) (off k : Nat)
    (avoid : Avoid l [(off, k)] 200) (fits : off + k ≤ 128 ∨ 136 ≤ off ∧ off + k ≤ 200)
    (value : readLE (storeLE k m (sp + word off) w) (sp + word off) k = x) :
    Kept p H sp g depth I start first ((off, k, x) :: l) cost (storeLE k m (sp + word off) w) := by
  have inner : off + k ≤ 200 := by omega
  have change : Changes [(sp + word off, k)] m (storeLE k m (sp + word off) w) :=
    .store (off := 0) (List.mem_singleton_self _) (by omega) (BitVec.add_zero _).symm _ _
  have e := h.frame.own (C := writerAssert) (rs := [(sp + word off, k)]) inner
    ⟨_, List.mem_singleton_self _, .refl _⟩ change
  have next := h.step (rs := [(off, k)]) e avoid (by simpa using fits)
  exact { next with
    holds := next.holds.cons (q := (off, k, x)) value
    inside := fun q mem => by
      rcases List.mem_cons.mp mem with rfl | mem
      · exact inner
      exact h.inside q mem }

/-- A field of the frame can be read. -/
theorem get (user : Canonical p) (h : Kept p H sp g depth I start first l cost m) (off k : Nat)
    (fits : off + k ≤ 200) : UserSpan p.readable (sp + word off) k :=
  user.read (h.frame.held.high h.frame.held.read fits)

/-- The function stores a word and continues. -/
theorem put (user : Canonical p) (h : Kept p H sp g depth I start first l cost m) (off k : Nat)
    (avoid : Avoid l [(off, k)] 200) (fits : off + k ≤ 128 ∨ 136 ≤ off ∧ off + k ≤ 200)
    (value : ∀ q, readLE (storeLE k q (sp + word off) w) (sp + word off) k = x)
    (run : ∀ q, Kept p H sp g depth I start first ((off, k, x) :: l) cost q →
      CheckedArrives p ⟨pc, r, f, q, fs⟩ post) :
    UserSpan p.writable (sp + word off) k ∧
      CheckedArrives p ⟨pc, r, f, storeLE k m (sp + word off) w, fs⟩ post :=
  ⟨user.write (h.frame.held.high h.frame.held.write (by dsimp only; omega)),
    run _ (h.save off k avoid fits (value _))⟩

end Kept

end BtcLean.Impl.ISA.X86.SegwitHash
