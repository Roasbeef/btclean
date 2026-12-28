import BtcLean.Impl.ISA.RV64.Decode.CopyWords
import BtcLean.Impl.ISA.RV64.Decode.PoolMove
import BtcLean.Impl.ISA.RV64.Decode.Staged

/-!
  # The transaction reader while it copies one script

  Checked claims:

  * `CopyAt.cut`: the function takes the slice and its place in the new array.
  * `CutAt.back`: they go back to the other ranges.
-/

namespace BtcLean.Impl.ISA.RV64.Decode

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Go

/-- The state between two calls. The slice at `z` and the `l` bytes at `w` belong to the
function, and the ranges `L` are kept. -/
structure CutAt (G : Program) (S : Given) (r : Nat → Word) (A : Activation) (f : Word) (k : Nat)
    (z w : Word) (l : Nat) (L : List (Word × Nat)) (heap : Memory) (s : Arena)
    (bs : List UInt8) : Prop where
  /-- The function runs. -/
  now : Now G S A (r 2 + 18446744073709551136#64) (txDepth G)
    (txFrame r :: txRanges r ++ [(z, 24), (w, l)]) (txFrame r :: txRanges r ++ [(z, 24), (w, l)])
    [] k heap
  /-- The script buffer and the other ranges. -/
  own : ArenaOwn G S A (r 2 + 18446744073709551136#64)
    (txFrame r :: txRanges r ++ [(z, 24), (w, l)])
    L heap (r 8) s
  /-- The arguments. -/
  frame : TxFrame G r f heap
  /-- The reader. -/
  buffer : BufferAt G S heap (r 12) bs

variable {G : Program} {S : Given} {r : Nat → Word} {A : Activation} {f z w : Word} {k l : Nat}
  {W L : List (Word × Nat)} {m : Memory} {s : Arena} {bs : List UInt8}

/-- The function takes the slice and its place in the new array. -/
theorem CopyAt.cut (h : CopyAt G S r A f k ((z, 24) :: (w, l) :: L) m s bs) :
    CutAt G S r A f k z w l L m s bs ∧ ([(z, 24), (w, l)].Pairwise Apart ∧
      ∀ q ∈ [(z, 24), (w, l)], Away q (txFrame r :: txRanges r)) := by
  obtain ⟨now, own⟩ := h.own.take (T := [_, _]) h.now
  exact ⟨⟨now, own, h.frame, h.buffer⟩, h.own.parts (T := [_, _])⟩

/-- They go back to the other ranges. -/
theorem CutAt.back (h : CutAt G S r A f k z w l L m s bs)
    (parts : [(z, 24), (w, l)].Pairwise Apart ∧
      ∀ q ∈ [(z, 24), (w, l)], Away q (txFrame r :: txRanges r)) :
    CopyAt G S r A f k ((z, 24) :: (w, l) :: L) m s bs := by
  obtain ⟨now, own⟩ := h.own.put (ks := txFrame r :: txRanges r) (T := [_, _]) h.now parts
  exact ⟨now, own, h.frame, h.buffer⟩

/-- A range inside a pool is left alone by the caller. -/
theorem Pool.held_inside {sp : Word} {l' hs : List (Word × Nat)} {q : Word × Nat}
    (pool : Pool G S A sp l' hs m) (h : Inside [q] hs) : Held G sp m q := fun x hit => by
  obtain ⟨u, one, two⟩ := h _ (.head _) x hit
  exact pool.held u one x two

/-- `memmove` copies bytes from any range that the caller leaves alone. -/
theorem leads_memmove (rt : Runtime G) {u : Nat → Word} {n : Nat}
    (ready : Ready G S u m [(u 10, n)] [] G.deep 0) (size : u 12 = BitVec.ofNat 64 n)
    (small : n < 2 ^ 32) (own : Owned G.p.readable G.p.writable 1 (u 10, n))
    (shown : Shown G.p.readable 1 (u 11, n)) (held : Held G (u 2) m (u 11, n))
    (apart : Apart (u 11, n) (u 10, n)) :
    Wide.Leads G.p G.lib ⟨0x81fc0#64, u, m⟩ (Returned G ⟨0x81fc0#64, u, m⟩ [(u 10, n)] 0
      fun _ heap => Copy m heap (u 10) (u 11) n) := by
  refine rt.memmove S u m n { ready with shown := ?_, separate := ?_ } size small own shown
  · exact List.forall_mem_singleton.mpr held
  · exact ⟨List.forall_mem_singleton.mpr fun x one two => apart x two one, trivial⟩

end BtcLean.Impl.ISA.RV64.Decode
