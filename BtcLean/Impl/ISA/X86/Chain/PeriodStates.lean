import BtcLean.Impl.ISA.RV64.Chain.PeriodBlock
import BtcLean.Impl.ISA.X86.Chain.PeriodRun

/-!
  # The places in btcd's loop over the periods on x86-64

  Each proof of a part of `thresholdState` ends at one of these places. The word `fs` is the
  segment base of the goroutine.

  Checked claims: none. This module describes the places.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Given StateView back hashKey)
open BtcLean.Impl.ISA.RV64.Chain (PeriodBlock PeriodSite)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Consensus Wide Go BlockRules

/-- The head of the loop that goes back. The slice has the last blocks of `j` periods, and the
node of the next one is in RAX. -/
def PeriodHead (G : Program) (S : Given) (W : StateView) (J : PeriodSite) (j : Nat)
    (ms : List (Word × Nat)) (c : Finmap fun _ : List (BitVec 8) => Nat) (r : Nat → Word)
    (m : Memory) (fs : Word) (k : Nat) (s : State) : Prop :=
  s.pc = 0x7b93e6#64 ∧ s.fsBase = fs ∧
    ∃ e cap u, PeriodRun G S W J e cap j ms c r s.regs m s.mem k ∧
      s.regs 0 = back S J.a (j * J.period) ∧ s.regs 1 = u ∧ s.regs 2 = BitVec.ofNat 64 j ∧
      s.regs 3 = BitVec.ofNat 64 J.period ∧ s.regs 6 = BitVec.ofNat 64 cap ∧ s.regs 7 = e ∧
      (u = 0#64 ∧ j = 0 ∧ cap = 0 ∨ u = 1#64)

/-- The loop that goes back has found a known state. The node of the block is in RAX. -/
def PeriodStop (G : Program) (S : Given) (W : StateView) (J : PeriodSite) (j : Nat)
    (ms : List (Word × Nat)) (c : Finmap fun _ : List (BitVec 8) => Nat) (r : Nat → Word)
    (m : Memory) (fs : Word) (k : Nat) (s : State) : Prop :=
  s.pc = 0x7b95b7#64 ∧ s.fsBase = fs ∧
    ∃ e cap, PeriodRun G S W J e cap j ms c r s.regs m s.mem k ∧ j < J.count ∧
      s.regs 0 = back S J.a (j * J.period) ∧ s.regs 2 = BitVec.ofNat 64 j ∧
      s.regs 3 = BitVec.ofNat 64 J.period ∧ s.regs 7 = e ∧
      readLE s.mem (r 4 + 18446744073709551496#64) 8 = BitVec.ofNat 64 j ∧
      readLE s.mem (r 4 + 18446744073709551536#64) 8 = e ∧
      ∀ x y l, PeriodBlock G.base S J j x y l → (c.lookup (hashKey x.hash)).isSome

/-- The map does not have the state of the last block of the period `j`. -/
def PeriodMiss (G : Program) (S : Given) (W : StateView) (J : PeriodSite) (j : Nat)
    (ms : List (Word × Nat)) (c : Finmap fun _ : List (BitVec 8) => Nat) (r : Nat → Word)
    (m : Memory) (fs : Word) (k : Nat) (s : State) : Prop :=
  s.pc = 0x7b9432#64 ∧ s.fsBase = fs ∧
    ∃ e cap u, PeriodRun G S W J e cap j ms c r s.regs m s.mem k ∧ j < J.count ∧
      readLE s.mem (r 4 + 18446744073709551528#64) 8 = back S J.a (j * J.period) ∧
      readLE s.mem (r 4 + 18446744073709551552#64) 8 = back S J.a (j * J.period) + 16#64 ∧
      readLE s.mem (r 4 + 18446744073709551496#64) 8 = BitVec.ofNat 64 j ∧
      readLE s.mem (r 4 + 18446744073709551504#64) 8 = BitVec.ofNat 64 cap ∧
      readLE s.mem (r 4 + 18446744073709551536#64) 8 = e ∧
      readLE s.mem (r 4 + 18446744073709551491#64) 1 = u ∧
      (u = 0#64 ∧ j = 0 ∧ cap = 0 ∨ u = 1#64) ∧
      ∀ x y l, PeriodBlock G.base S J j x y l → c.lookup (hashKey x.hash) = none

/-- The slice has room for the node `v`. The function goes on to store it. -/
def PeriodRoom (G : Program) (S : Given) (W : StateView) (J : PeriodSite) (v : Word) (j : Nat)
    (ms : List (Word × Nat)) (c : Finmap fun _ : List (BitVec 8) => Nat) (r : Nat → Word)
    (m : Memory) (fs : Word) (k : Nat) (s : State) : Prop :=
  s.pc = 0x7b94d0#64 ∧ s.fsBase = fs ∧
    ∃ e cap, PeriodRun G S W J e cap j ms c r s.regs m s.mem k ∧ j < cap ∧
      s.regs 0 = 1#64 ∧ s.regs 1 = BitVec.ofNat 64 cap ∧ s.regs 2 = BitVec.ofNat 64 (j + 1) ∧
      s.regs 7 = e ∧ readLE s.mem (r 4 + 18446744073709551528#64) 8 = v

/-- The head of the loop that goes forward. The slice has the last blocks of `j` periods, and
the function knows the state of the period `n`. -/
def PeriodForward (G : Program) (S : Given) (W : StateView) (J : PeriodSite) (j n : Nat)
    (ms : List (Word × Nat)) (c : Finmap fun _ : List (BitVec 8) => Nat) (r : Nat → Word)
    (m : Memory) (fs : Word) (k : Nat) (s : State) : Prop :=
  s.pc = 0x7b96ab#64 ∧ s.fsBase = fs ∧
    ∃ e cap, PeriodRun G S W J e cap j ms c r s.regs m s.mem k ∧
      s.regs 0 = BitVec.ofNat 64 (stateCode (periodState J.F J.period J.threshold J.chain n)) ∧
      s.regs 2 = BitVec.ofNat 64 n + 18446744073709551615#64 ∧
      s.regs 3 = BitVec.ofNat 64 J.period ∧ s.regs 7 = e ∧
      readLE s.mem (r 4 + 18446744073709551536#64) 8 = e

/-- The function has the new state in AL. It has not stored it yet. -/
def PeriodJudged (G : Program) (S : Given) (W : StateView) (J : PeriodSite) (j n : Nat)
    (ms : List (Word × Nat)) (c : Finmap fun _ : List (BitVec 8) => Nat) (r : Nat → Word)
    (m : Memory) (fs : Word) (k : Nat) (s : State) : Prop :=
  s.pc = 0x7b96d8#64 ∧ s.fsBase = fs ∧
    ∃ e cap, PeriodRun G S W J e cap j ms c r s.regs m s.mem k ∧
      (s.regs 0).setWidth 8 =
        BitVec.ofNat 8 (stateCode (periodState J.F J.period J.threshold J.chain n)) ∧
      s.regs 3 = 0#64 ∧
      readLE s.mem (r 4 + 18446744073709551512#64) 8 = BitVec.ofNat 64 n ∧
      readLE s.mem (r 4 + 18446744073709551520#64) 8 = back S J.a (n * J.period) ∧
      readLE s.mem (r 4 + 18446744073709551536#64) 8 = e

/-- The loop that goes back has ended. The map has room for the states of the periods in the
slice, and `rest` of the heap is left. -/
def PeriodsKnown (G : Program) (S : Given) (W : StateView) (J : PeriodSite) (size : Nat)
    (r : Nat → Word) (m : Memory) (fs : Word) (rest : Nat) (s : State) : Prop :=
  ∃ j ms c k, j ≤ J.count ∧ c.keys.card + j ≤ size ∧ rest ≤ k ∧
    (PeriodStop G S W J j ms c r m fs k s ∨ PeriodForward G S W J j j ms c r m fs k s)

/-- The function has returned the number `x` of a state. Its map has right states for at most
`size` blocks, and nobody has the lock of the index. -/
def PeriodsReturned (G : Program) (W : StateView) (J : PeriodSite) (size x : Nat)
    (r : Nat → Word) (m : Memory) (g : Flags) (fs : Word) : State → Prop :=
  Returned G ⟨BtcLean.Impl.ISA.BlockImages.btcdAMD64ThresholdStateBase, r, g, m, fs⟩
    ((r 4 + 8#64, 40) :: (J.i + 40#64, 4) :: J.old) J.cost
    fun q heap => q 0 = BitVec.ofNat 64 x ∧ q 3 = 0#64 ∧ readLE heap (J.i + 40#64) 4 = 0#64 ∧
      ∃ ms c, W.holds heap J.p ms c ∧ c.keys.card ≤ size ∧
        (∀ s ∈ ms, BtcLean.Impl.ISA.RV64.Go.Fresh G.base m heap J.old s) ∧
        ∀ b s, c.lookup b = some s → ∃ H, b = hashKey H ∧ J.T H ≠ [] ∧ s = J.code H

end BtcLean.Impl.ISA.X86.Chain
