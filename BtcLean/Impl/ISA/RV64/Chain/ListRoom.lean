import BtcLean.Impl.ISA.RV64.Chain.Go.Call

/-!
  # The frame of btcd's Block.Transactions on RV64

  The method has a frame of 88 bytes. Its caller has a place for the argument above the
  frame.

  Checked claims:
  * `ListRoom.leave`: a return from the method.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic
open Wide Go

variable {G : Program} {u : Nat → Word} {a sp entry base x : Word}

/-- The storage of the method and the facts about its caller. -/
structure ListRoom (G : Program) (u : Nat → Word) (base sp a : Word) : Prop where
  /-- The frame. -/
  frame : Owned G.p.readable G.p.writable 8 (sp, 88)
  /-- The place of the argument. -/
  spill : Owned G.p.readable G.p.writable 8 (sp + 96#64, 8)
  /-- The place of the slice and of the flag. -/
  cells : Owned G.p.readable G.p.writable 8 (a + 72#64, 32)
  /-- The frame does not meet the block. -/
  apart : Apart (sp, 88) (a + 72#64, 32)
  /-- The place of the argument does not meet it. -/
  apart' : Apart (sp + 96#64, 8) (a + 72#64, 32)
  /-- The stack pointer of the caller. -/
  top : u 2 = sp + 88#64
  /-- It is on the stack. -/
  high : (u 2).toNat ≤ G.top
  /-- The call starts at this stack pointer. -/
  base : base = u 2
  /-- The return address is even. -/
  link : (u 1).toNat % 2 = 0
  /-- The register of the goroutine. -/
  thread : u 27 = G.thread

/-- A return from the method. -/
theorem ListRoom.leave {S : Given} {q : Nat → Word} {ws w l n : List (Word × Nat)}
    {cost depth k : Nat} {m₀ m m' : Memory} {out : (Nat → Word) → Memory → Prop}
    (room : ListRoom G u base sp a) (now : Now G S ⟨base, ws, cost, m₀⟩ sp depth w l n k m)
    (stores : Changes w m m') (at_ : x = u 1) (top : q 2 = sp + 88#64)
    (thread : q 27 = G.thread) (ok : out q m') :
    Leads G.p G.lib ⟨x &&& 18446744073709551614#64, q, m'⟩
      (Returned G ⟨entry, u, m₀⟩ ws cost out) := by
  obtain rfl := room.base
  exact now.back stores room.link at_ (top.trans room.top.symm) (thread.trans room.thread.symm)
    fun _ => ok

end BtcLean.Impl.ISA.RV64.Chain
