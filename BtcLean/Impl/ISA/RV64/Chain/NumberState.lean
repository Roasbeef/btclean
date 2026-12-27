import BtcLean.Impl.ISA.BlockImages.BtcdBlockContextRV64
import BtcLean.Impl.ISA.BlockImages.BtcdJumpsRV64
import BtcLean.Impl.ISA.RV64.Chain.Go.BuilderAt
import BtcLean.Impl.ISA.RV64.Chain.Go.Call
import BtcLean.Impl.ISA.RV64.WideLoaded

/-!
  # The state of btcd's ScriptBuilder.AddInt64 on RV64

  The function writes the bytes of a number to a buffer in its frame.

  Checked claims: the structure only collects facts.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

/-- The function has started with the registers `r` in the memory `m`. The builder has an
empty script in the array `d`. Now the memory is `heap` and the registers are `q`. -/
structure NumberState (G : Program) (S : Given) (r : Nat → Word) (m : Memory) (d : Word)
    (heap : Memory) (q : Nat → Word) : Prop where
  /-- The run is in the function. -/
  now : Now G S ⟨r 2, [(r 2 + 8#64, 16), (r 10, 40), (d, 5)], G.fee + 24, m⟩
    (r 2 + 18446744073709551464#64) (G.deep + 112 + 80)
    [(r 2 + 18446744073709551464#64, 152), (r 2 + 8#64, 16), (r 10, 40), (d, 5)]
    [(r 2 + 18446744073709551464#64, 152), (r 2 + 8#64, 16), (r 10, 40), (d, 5)] []
    (G.fee + 24) heap
  /-- The calls. -/
  jumps : Linked G.p BtcdJumpsRV64.image heap
  /-- The code. -/
  code : Linked G.p BtcdBlockContextRV64.image heap
  /-- The frame. -/
  frame : Owned G.p.readable G.p.writable 8 (r 2 + 18446744073709551464#64, 152)
  /-- The frame meets no other range. -/
  away : Away (r 2 + 18446744073709551464#64, 152) [(r 2 + 8#64, 16), (r 10, 40), (d, 5)]
  /-- The places of the arguments meet no other range. -/
  separate0 : Away (r 2 + 8#64, 16) [(r 10, 40), (d, 5)]
  /-- The builder does not meet its array. -/
  separate1 : Away (r 10, 40) [(d, 5)]
  /-- The return address is even. -/
  link : (r 1).toNat % 2 = 0
  /-- The goroutine of the caller. -/
  thread' : r 27 = G.thread
  /-- The places of the arguments. -/
  args : Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 16)
  /-- The builder. -/
  cells : Owned G.p.readable G.p.writable 8 (r 10, 40)
  /-- Its array. -/
  array : Owned G.p.readable G.p.writable 1 (d, 5)
  /-- The fields of the builder. -/
  at_ : BuilderAt heap (r 10) d 0 5
  /-- The return address in the frame. -/
  back : readLE heap (r 2 + 18446744073709551464#64) 8 = r 1
  /-- The stack pointer. -/
  top : q 2 = r 2 + 18446744073709551464#64
  /-- The goroutine. -/
  thread : q 27 = G.thread
  /-- The builder is still in its register. -/
  at10 : q 10 = r 10

end BtcLean.Impl.ISA.RV64.Chain
