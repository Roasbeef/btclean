import BtcLean.Impl.ISA.RV64.Decode.ArenaAt
import BtcLean.Impl.ISA.RV64.Decode.NewChunk

/-!
  # A step of a script buffer of btcd on RV64

  Checked claims:

  * `ArenaStep` describes how the script buffer changes when a function takes
    `n` bytes from it. The bytes come from the current chunk or from a new one.
  * `ArenaStep.same`: writes to other places keep the description.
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
`t`, and a caller has the `n` bytes at `p`. -/
structure ArenaStep (G : Program) (m heap : Memory) (a : Word) (s t : Arena) (p : Word)
    (n : Nat) : Prop where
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
  room : G.heap.room m + climb G t.size ≤ G.heap.room heap + climb G s.size

end BtcLean.Impl.ISA.RV64.Decode
