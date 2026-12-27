import BtcLean.Impl.ISA.X86.Chain.HoldCore
import BtcLean.Impl.ISA.X86.Chain.HoldRegs

/-!
  # A running function of a reorganization on x86-64

  Checked claims:
  * `HoldRun.stores`: the function can write its own ranges.
  * `HoldRun.less`: it can forget some of them.
  * `HoldRun.forget`: it can forget loaded objects.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64.Chain
open BtcLean.Impl.ISA.RV64.Go (CoinState CoinView Given IndexView)
open BtcLean.Impl.ISA.Symbolic
open Wide Go

/-- The function runs with the registers `q` and the memory `m`. -/
structure HoldRun (G : Program) (V : IndexView) (C : CoinView) (S : Given) (H : HoldSite)
    (f n : List (Word × Nat)) (s : BestStore) (t : Word) (l : List BlockHeader)
    (W : Word → Word) (c : CoinState) (depth e : Nat) (q : Nat → Word) (m : Memory) : Prop
    extends HoldCore G V C S H f n s t l W c depth e m where
  /-- There is room for the return address of a callee. -/
  high : H.sp.toNat + 8 ≤ G.top
  /-- The fixed registers. -/
  regs : HoldRegs G (H.sp + 8#64) q

variable {G : Program} {V : IndexView} {C : CoinView} {S : Given} {H : HoldSite}
  {f f' n n' : List (Word × Nat)} {s : BestStore} {t : Word} {l : List BlockHeader}
  {W : Word → Word} {c c' : CoinState} {depth e e' : Nat} {q q' : Nat → Word} {m m' : Memory}

/-- The function can write its own ranges. -/
theorem HoldRun.stores (h : HoldRun G V C S H f n s t l W c depth e q m) (lib : IndexLibrary G V)
    (coins : CoinLibrary G V C H.b) (stores : Changes f m m')
    (regs : HoldRegs G (H.sp + 8#64) q') : HoldRun G V C S H f n s t l W c depth e q' m' :=
  ⟨HoldCore.stores h.toHoldRun lib coins stores, h.high, regs⟩

/-- The function can forget some of its ranges. -/
theorem HoldRun.less (h : HoldRun G V C S H f n s t l W c depth e q m) (sub : f'.Sublist f)
    (news : Covered n' n) (le : e' ≤ e) : HoldRun G V C S H f' n' s t l W c depth e' q m :=
  ⟨h.toHoldRun.less sub news le, h.high, h.regs⟩

/-- The function can forget loaded objects. -/
theorem HoldRun.forget (h : HoldRun G V C S H f n s t l W c depth e q m)
    (coins : CoinLibrary G V C H.b) (chain : c'.chain = c.chain) (stored : c'.stored = c.stored)
    (blocks : ∀ x B k, c'.blocks x B k → c.blocks x B k) (spent : ∀ x B, c'.spent x B → c.spent x B)
    (view : c'.view = c.view ∧ c'.inputs = c.inputs ∨ c'.view = none ∧ c'.inputs = none)
    (ahead : c'.ahead = c.ahead) (count : c'.count = c.count) :
    HoldRun G V C S H f n s t l W c' depth e q m :=
  ⟨⟨h.toHoldState, coins.forget h.coins chain stored blocks spent view ahead count⟩, h.high, h.regs⟩

end BtcLean.Impl.ISA.X86.Chain
