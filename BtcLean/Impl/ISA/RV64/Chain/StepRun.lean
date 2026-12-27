import BtcLean.Impl.ISA.RV64.Chain.StepCall

/-!
  # A run of btcd's thresholdStateTransition

  The function keeps its arguments in the frame of its caller. All parts of the run find
  them there.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide Go

/-- The function was called with the registers `r` and the memory `m`. It has reached the
registers `q` and the memory `heap`, and the rest of the run costs at most `k`. -/
structure StepRun (G : Program) (S : Given) (d b i : Word) (r q : Nat → Word) (m heap : Memory)
    (k : Nat) : Prop where
  /-- The state of the run. -/
  now : Now G S ⟨r 2, [(r 2 + 8#64, 40), (i + 40#64, 4)], 36 * G.fee + 352, m⟩
    (r 2 + 18446744073709551520#64) (G.deep + 128 + 72 + 256 + 192 + 80 + 136 + 32)
    [(r 2 + 18446744073709551520#64, 96), (r 2 + 8#64, 40), (i + 40#64, 4)]
    [(r 2 + 18446744073709551520#64, 96), (r 2 + 8#64, 40), (i + 40#64, 4), (r 13, 16)] [] k heap
  /-- The code is loaded. -/
  code : VoteCode G heap
  /-- The stack pointer. -/
  top : q 2 = r 2 + 18446744073709551520#64
  /-- The goroutine. -/
  thread : q 27 = G.thread
  /-- The return address. -/
  back : readLE heap (r 2 + 18446744073709551520#64) 8 = r 1
  /-- The last block of the period. -/
  node : readLE heap (r 2 + 16#64) 8 = r 11
  /-- The methods of the question. -/
  methods : readLE heap (r 2 + 24#64) 8 = 0x5dd370#64
  /-- The object of the question. -/
  object : readLE heap (r 2 + 32#64) 8 = r 13
  /-- The question is still there. -/
  ask : CheckerAt G heap (r 13) d b
  /-- Nobody has the lock of the index. -/
  free : readLE heap (i + 40#64) 4 = 0#64

end BtcLean.Impl.ISA.RV64.Chain
