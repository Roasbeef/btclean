import BtcLean.Impl.ISA.RV64.Chain.Go.Stretch
import BtcLean.Impl.ISA.X86.Chain.Go.Midway

/-!
  # A stretch of a function that writes few ranges on x86-64

  A log line takes many instructions, but it changes only a small part of the
  frame. Its proof can forget the other ranges, much like the proof of a callee.

  Checked claims:
  * `arrived`: the end of the stretch.
  * `Arrived.behind`: the function goes on behind the stretch.
-/

namespace BtcLean.Impl.ISA.X86.Go

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64.Go (Activation Given Now Pool)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The run has reached the address `at_`. The function has started with the
registers `r` and the memory `m₀`, and its frame has `n` bytes. Since the memory
`m` the run has written only the ranges `rs` at or above `sp`. -/
structure Arrived (G : Program) (at_ fs sp : Word) (n : Nat) (r : Nat → Word) (m₀ m : Memory)
    (rs : List (Word × Nat)) (cost : Nat) (t : State) : Prop where
  /-- The next instruction. -/
  at_ : t.pc = at_
  /-- The thread base is the same. -/
  tls : t.fsBase = fs
  /-- The frame. -/
  mid : Midway G n r m₀ t.regs t.mem
  /-- Bytes in use stay in use. -/
  live : ∀ x, G.heap.live m x → G.heap.live t.mem x
  /-- The heap has shrunk by at most the cost. -/
  room : G.heap.room m ≤ G.heap.room t.mem + cost
  /-- The records are in order. -/
  tidy : G.tidy t.mem
  /-- All other bytes in use are unchanged. -/
  kept : ∀ x, G.heap.Safe sp m x → Outside rs x → t.mem x = m x

variable {G : Program} {S : Given} {A : Activation} {sp at_ fs : Word} {depth k n cost : Nat}
  {w l new rs hs : List (Word × Nat)} {m m₀ m' : Memory} {r q : Nat → Word} {g : Flags} {t : State}

/-- The end of the stretch. -/
theorem arrived (now : Now G.base S ⟨sp, rs, cost, m⟩ sp depth w l new k m')
    (mid : Midway G n r m₀ q m') :
    Leads G.p G.lib ⟨at_, q, g, m', fs⟩ (Arrived G at_ fs sp n r m₀ m rs cost) := by
  refine .done ⟨rfl, rfl, mid, now.live, ?_, now.world.tidy, now.kept⟩
  have one : G.heap.room m + k ≤ G.heap.room m' + cost := now.room
  dsimp only
  omega

/-- The function behind the stretch. -/
theorem Arrived.behind (back : Arrived G at_ fs sp n r m₀ m rs cost t)
    (now : Now G.base S A sp depth w l new k m) (pool : Pool G.base S A sp l hs m)
    (sub : Covered rs w) (use : Covered rs l) (cheap : cost ≤ k) :
    Now G.base S A sp depth w l new (k - cost) t.mem ∧ Pool G.base S A sp l hs t.mem ∧
      Spares l rs m t.mem ∧ (∀ s ∈ hs, Same s m t.mem) ∧ Still S.I S.start t.mem :=
  now.behind (G := G.base) (out := fun _ _ => True) (at_ := at_)
    (t := ⟨at_, fun k => if k = 1 then at_ else if k = 2 then sp else G.thread, t.mem⟩) pool
    ⟨rfl, rfl, rfl, back.live, back.room, back.tidy, back.kept, trivial⟩ sub use cheap

end BtcLean.Impl.ISA.X86.Go
