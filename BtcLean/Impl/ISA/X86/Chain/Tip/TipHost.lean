import BtcLean.Impl.ISA.BlockImages.CoreActiveAMD64
import BtcLean.Impl.ISA.RV64.Chain.Tip.TipPlace
import BtcLean.Impl.ISA.X86.Chain.Host
import BtcLean.Impl.ISA.X86.Chain.Tips.ChainCode
import BtcLean.Impl.ISA.X86.Chain.Tips.TipCover

/-!
  # What a function of Core that changes the tip needs on x86-64

  The binary has a multithreaded C++ runtime. The reference counts of a block use a lock if the
  address of a function of the thread library is not null.

  Checked claims:
  * `TipHost` states the assumptions. It has no proof of its own.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Given TipPlace)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

/-- The code, the constants and the allocator that a function which changes the tip needs. The
code is in the memory `m0`. -/
structure TipHost (p : Permissions) (lib : Library) (H : Heap (UserData p)) (T : TipPlace)
    (fs : Word) (m0 : Memory) : Prop where
  /-- The guard and the library. -/
  host : Host p lib fs
  /-- The code of the chain selection. -/
  code : ChainCode p m0
  /-- The code of the functions that change the active chain. -/
  act : Linked p CoreActiveAMD64.image m0
  /-- The allocator. -/
  cover : TipCover p lib H
  /-- The program has more than one thread. -/
  threads : Given (user p) 8 (16514432#64, 8) ∧ readLE m0 16514432#64 8 ≠ 0#64
  /-- The constant for the two counters of a new reference record. -/
  one : Given (user p) 8 (12406520#64, 8) ∧ readLE m0 12406520#64 8 = 4294967297#64
  /-- The queue of events. -/
  signals : T.signals ≠ 0#64

end BtcLean.Impl.ISA.X86.Chain
