import BtcLean.Impl.ISA.BlockImages.BtcdBlockContextAMD64
import BtcLean.Impl.ISA.RV64.Chain.Go.BuilderAt
import BtcLean.Impl.ISA.X86.Chain.Go.Midway

/-!
  # The state of btcd's ScriptBuilder.AddInt64 on x86-64

  The function writes the bytes of a number to a buffer in its frame.

  Checked claims: the structure only collects facts.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Given Now BuilderAt)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

/-- The function has started with the registers `r` in the memory `m`. The builder has an
empty script in the array `d`. Now the memory is `heap` and the registers are `q`. -/
structure NumberState (G : Program) (S : Given) (r : Nat → Word) (m : Memory) (d : Word)
    (heap : Memory) (q : Nat → Word) : Prop where
  /-- The function could start. -/
  ready : Ready G S r m [(r 4 + 8#64, 16), (r 0, 40), (d, 5)] [] (G.deep + 112 + 88 + 152)
    (G.fee + 24)
  /-- The places of the arguments. -/
  args : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 16)
  /-- The builder. -/
  cells : Owned (reads G.p) (writes G.p) 8 (r 0, 40)
  /-- Its array. -/
  array : Owned (reads G.p) (writes G.p) 1 (d, 5)
  /-- The run is in the function. -/
  now : Now G.base S ⟨r 4, [(r 4 + 8#64, 16), (r 0, 40), (d, 5)], G.fee + 24, m⟩
    (r 4 + 18446744073709551464#64) (G.deep + 112 + 88)
    [(r 4 + 18446744073709551464#64, 152), (r 4 + 8#64, 16), (r 0, 40), (d, 5)]
    [(r 4 + 18446744073709551464#64, 152), (r 4 + 8#64, 16), (r 0, 40), (d, 5), (r 4, 8)] []
    (G.fee + 24) heap
  /-- The code. -/
  code : Linked G.p BtcdBlockContextAMD64.image heap
  /-- The fields of the builder. -/
  at_ : BuilderAt heap (r 0) d 0 5
  /-- The registers and the saved words. -/
  mid : Midway G 144 r m q heap
  /-- The builder is still in its register. -/
  at0 : q 0 = r 0

end BtcLean.Impl.ISA.X86.Chain
