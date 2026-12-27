import BtcLean.Impl.ISA.Tape.Callee

/-!
  # The effect of a called function
-/

namespace BtcLean.Impl.ISA.Tape

open BtcLean.Impl.Btcd.RiscV (Word Memory)

/-- The function has computed its results. The registers and the memory at the start come
first. -/
structure Callee.Done (c : Callee) (F : List Word → Nat → Word) (r : Nat → Word) (m : Memory)
    (r' : Nat → Word) (m' : Memory) : Prop where
  /-- Some registers keep their contents. -/
  kept : ∀ i ∈ c.kept, r' i = r i
  /-- The results depend on the arguments. -/
  outs : ∀ j x, (c.outs r m' r')[j]? = some x → x = F (c.args r m) j
  /-- The other memory does not change. -/
  rest : ∀ x, (∀ s ∈ c.shapes, s.writable = true →
    s.size ≤ (x - s.start (c.place 0 r)).toNat) → m' x = m x

end BtcLean.Impl.ISA.Tape
