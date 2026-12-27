import BtcLean.Impl.ISA.RV64.Decode.ArenaAt
import BtcLean.Impl.ISA.RV64.Decode.NewChunk

/-!
  # A step of a script buffer of btcd on RV64

  Checked claims:

  * `ArenaStep` describes how the script buffer changes when a function takes
    `n` bytes from it. The bytes come from the current chunk or from a new one.
  * `ArenaStep.across`: a step in the middle of a run is a step of the whole run.
  * `ArenaStep.none`: a function that takes nothing makes such a step.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic
open Go

/-- The array of pointers and the new chunk are new, and they do not meet. -/
def Joined (G : Program) (m heap : Memory) (s t : Arena) (p : Word) (n : Nat) : Prop :=
  ∃ c i, NewChunk G m heap c i ∧ t.chunks = s.chunks ++ [c] ∧ t.data = c.data ∧
    t.size = c.size ∧ t.off = n ∧ p = c.data ∧
      Fresh G m heap [(s.array, 8 * s.room)] (t.array, 8 * t.room) ∧
        Apart (t.array, 8 * t.room) (c.box, 24) ∧ Apart (t.array, 8 * t.room) (c.data, c.size)

/-- The script buffer at `a` had the values `s` in `m`. In `heap` it has the values
`t`, and a caller has the `n` bytes at `p`. The function took at most `cost` from
the heap for other objects. -/
structure ArenaStep (G : Program) (m heap : Memory) (a : Word) (s t : Arena) (p : Word)
    (n cost : Nat) : Prop where
  /-- The structure has the new values. -/
  at_ : ArenaAt G heap a t
  /-- The new bytes are in use. -/
  used : t.used = s.used + n
  /-- They come from the current chunk or from a new one. -/
  place : (t = { s with off := s.off + n, used := s.used + n } ∧
    (n ≠ 0 → p = s.data + BitVec.ofNat 64 s.off)) ∨ Joined G m heap s t p n
  /-- The program may write them. -/
  own : Owned G.p.readable G.p.writable 1 (p, n)
  /-- The heap still has room for all larger chunks. -/
  room : G.heap.room m + climb G t.size ≤ G.heap.room heap + climb G s.size + cost

variable {G : Program} {m₀ m heap heap' : Memory} {a p : Word} {s t : Arena} {n cost : Nat}

/-- The first and the last part of a run do not write the script buffer. -/
theorem ArenaStep.across {cost' : Nat} (h : ArenaStep G m heap a s t p n cost)
    (first : ∀ x, G.heap.live m₀ x → G.heap.live m x)
    (last : ∀ c, t.chunks = s.chunks ++ [c] → ∀ y ∈ [(c.box, 24), (c.data, c.size),
      (t.array, 8 * t.room)], ∀ x, Hits y x → G.heap.live heap x → G.heap.live heap' x)
    (one : Same (a, 72) heap heap') (two : Same (t.array, 8 * t.room) heap heap')
    (three : ∀ c, t.chunks = s.chunks ++ [c] → Same (c.box, 24) heap heap')
    (room : G.heap.room m₀ + climb G t.size ≤ G.heap.room heap' + climb G s.size + cost') :
    ArenaStep G m₀ heap' a s t p n cost' where
  at_ := h.at_.same one two
  used := h.used
  place := h.place.imp_right fun ⟨c, i, new, more, rest⟩ =>
    ⟨c, i, ⟨new.at_.same (three c more), fresh_across new.box first (last c more _ (by simp)),
      fresh_across new.data first (last c more _ (by simp)), new.apart⟩, more, rest.1,
        rest.2.1, rest.2.2.1, rest.2.2.2.1,
        fresh_across rest.2.2.2.2.1 first (last c more _ (by simp)), rest.2.2.2.2.2⟩
  own := h.own
  room := room

/-- A step that takes nothing. -/
theorem ArenaStep.none (h : ArenaAt G heap a s)
    (room : G.heap.room m ≤ G.heap.room heap + cost) : ArenaStep G m heap a s s 0#64 0 cost where
  at_ := h
  used := rfl
  place := .inl ⟨rfl, fun no => (no rfl).elim⟩
  own := ⟨⟨Nat.mod_one _, by simp, fun _ no => (Nat.not_lt_zero _ no).elim⟩, by simp,
    fun _ no => (Nat.not_lt_zero _ no).elim⟩
  room := by omega

end BtcLean.Impl.ISA.RV64.Decode
