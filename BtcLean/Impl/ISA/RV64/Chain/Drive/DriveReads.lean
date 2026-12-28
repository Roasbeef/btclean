import BtcLean.Impl.ISA.RV64.Chain.Drive.DrivePlace
import BtcLean.Impl.ISA.RV64.Chain.Drive.DriveReady

/-!
  # The words of the node that `ActivateBestChain` of Core reads

  The function reads a few words of the `Chainstate` and the `ChainstateManager` itself. All of
  them are in the ranges of the node.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open Wide

variable {σ : Type}

/-- A word of the node that the program may read. -/
structure NodeWord (p : Permissions) (parts : List (Word × Nat)) (al : Nat) (a : Word) (n : Nat) :
    Prop where
  /-- The program may read it. -/
  shown : Shown p.readable al (a, n)
  /-- It is part of the node. -/
  held : Held parts (a, n)

/-- The words of the node in the state `s`. -/
structure DriveReads (p : Permissions) (P : DrivePlace) (M : DriveModel σ) (s : σ) (m : Memory) :
    Prop where
  /-- The pointer to the pool of waiting transactions. -/
  waits : NodeWord p (M.parts s) 8 (P.state + 40#64) 8 ∧ readLE m (P.state + 40#64) 8 = P.waiting
  /-- The flag that turns the chain state off. -/
  off : NodeWord p (M.parts s) 1 (P.state + 56#64) 1 ∧
    readLE m (P.state + 56#64) 1 = if M.disabled s then 1#64 else 0#64
  /-- The pointer to the `ChainstateManager`. -/
  owner : NodeWord p (M.parts s) 8 (P.state + 80#64) 8 ∧
    readLE m (P.state + 80#64) 8 = P.chainman
  /-- The active chain is a vector with the tip at its end. -/
  chain : NodeWord p (M.parts s) 8 (P.state + 88#64) 16 ∧
    ∃ lo hi, readLE m (P.state + 88#64) 8 = lo ∧ readLE m (P.state + 96#64) 8 = hi ∧
      (M.tip s = 0#64 ∧ hi = lo ∨ M.tip s ≠ 0#64 ∧ hi ≠ lo ∧
        NodeWord p (M.parts s) 8 (hi - 8#64) 8 ∧ readLE m (hi - 8#64) 8 = M.tip s)
  /-- The queue of events. -/
  hears : NodeWord p (M.parts s) 8 (P.chainman + 2008#64) 8 ∧
    readLE m (P.chainman + 2008#64) 8 = P.signals
  /-- The object that hears about a new tip, its table and its function `blockTip`. -/
  notices : NodeWord p (M.parts s) 8 (P.chainman + 2000#64) 8 ∧
    readLE m (P.chainman + 2000#64) 8 = P.notices ∧
      NodeWord p (M.parts s) 8 P.notices 8 ∧ readLE m P.notices 8 = P.table ∧
        NodeWord p (M.parts s) 8 (P.table + 16#64) 8 ∧ readLE m (P.table + 16#64) 8 = P.notify
  /-- The flag that says that blocks are read again from the files. -/
  reads : NodeWord p (M.parts s) 1 (P.chainman + 2521#64) 1
  /-- The flag that asks the node to stop. -/
  asks : NodeWord p (M.parts s) 8 (P.chainman + 1824#64) 8 ∧
    readLE m (P.chainman + 1824#64) 8 = P.interrupt
  /-- The function that restarts the indexes. -/
  restarts : NodeWord p (M.parts s) 8 (P.chainman + 1808#64) 16
  /-- The best candidate has a hash. -/
  named : M.best s ≠ 0#64 → NodeWord p (M.parts s) 8 (M.best s) 8 ∧
    ∃ h, readLE m (M.best s) 8 = h ∧ h ≠ 0#64 ∧ NodeWord p (M.parts s) 1 h 32

end BtcLean.Impl.ISA.RV64.Chain
