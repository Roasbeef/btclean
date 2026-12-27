import BtcLean.Impl.ISA.RV64.Chain.Go.Tactic
import BtcLean.Impl.ISA.RV64.Chain.SanityCall

/-!
  # The frame of btcd's checkBlockContext on RV64

  Checked claims:
  * `BlockContextRoom.leave`: a return from the function.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic
open Wide Go

/-- The storage of the function and the facts about its caller. -/
structure BlockContextRoom (G : Program) (c : SanityCall) : Prop where
  /-- The frame. -/
  frame : Owned G.p.readable G.p.writable 8 (c.sp, 208)
  /-- The place of the arguments. -/
  args : Owned G.p.readable G.p.writable 8 (c.sp + 216#64, 32)
  /-- The frame does not have the words of the chain. -/
  apart : Apart (c.sp, 208) (c.r 10 + 240#64, 16)
  /-- The place of the arguments does not have them. -/
  apart' : Apart (c.sp + 216#64, 32) (c.r 10 + 240#64, 16)
  /-- The stack pointer of the caller. -/
  top : c.r 2 = c.sp + 208#64
  /-- The call starts at this stack pointer. -/
  base : c.A.base = c.r 2
  /-- The return address is even. -/
  link : (c.r 1).toNat % 2 = 0
  /-- The register of the goroutine. -/
  thread : c.r 27 = G.thread

variable {G : Program} {S : Given} {c : SanityCall} {pc x : Word} {depth k : Nat}
  {w l n : List (Word × Nat)} {m m' : Memory} {q : Nat → Word}
  {out : (Nat → Word) → Memory → Prop}

/-- A return from the function. -/
theorem BlockContextRoom.leave (room : BlockContextRoom G c)
    (now : Now G S c.A c.sp depth w l n k m) (stores : Changes w m m') (at_ : x = c.r 1)
    (top : q 2 = c.sp + 208#64) (thread : q 27 = G.thread) (ok : out q m') :
    Leads G.p G.lib ⟨x &&& 18446744073709551614#64, q, m'⟩
      (Returned G ⟨pc, c.r, c.A.mem⟩ c.A.writes c.A.cost out) := by
  obtain ⟨-, -, -, -, up, base, link, thread'⟩ := room
  obtain ⟨⟨b, ws, cost, entry⟩, r, sp, bs, txs, hs⟩ := c
  dsimp only at *
  subst base
  exact Now.back (r := r) now stores link at_ (top.trans up.symm) (thread.trans thread'.symm)
    fun _ => ok

end BtcLean.Impl.ISA.RV64.Chain
