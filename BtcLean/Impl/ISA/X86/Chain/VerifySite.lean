import BtcLean.Impl.ISA.X86.Chain.Go.Program
import BtcLean.Impl.ISA.X86.Chain.Go.StoreSite
import BtcLean.Impl.ISA.X86.Chain.Go.SwitchLists
import BtcLean.Impl.ISA.RV64.Chain.HoldSite
import BtcLean.Impl.ISA.X86.Chain.VerifyPlace

/-!
  # What stays true during verifyReorganizationValidity on x86-64
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.RV64.Go (Given listRanges)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Impl.ISA.RV64.Chain
open Go Wide

/-- The method `View` of the database is at `g`. The lists belong to the ranges that no call
changes. -/
structure VerifySite (G : Program) (S : Given) (H : HoldSite) (g : Word) (J : VerifyPlace) :
    Prop where
  /-- The database. -/
  store : StoreSite G S H.b g
  /-- The pointer to the coin cache can be read. -/
  cache : Shown (reads G.p) 8 (H.b + 184#64, 8)
  /-- No function changes it. -/
  cache' : Within S.I (H.b + 184#64, 8)
  /-- The pointers to the index and to the view can be read. -/
  index : Shown (reads G.p) 8 (H.b + 160#64, 16)
  /-- The frame is on the stack. -/
  high : H.sp.toNat + 408 ≤ G.top
  /-- The frame. -/
  frame : Owned (reads G.p) (writes G.p) 8 (H.sp, 408)
  /-- The return address, the space for the error and the arguments. -/
  spill : Owned (reads G.p) (writes G.p) 8 (H.sp + 408#64, 48)
  /-- The array of blocks to detach. -/
  one : Owned (reads G.p) (writes G.p) 8 (J.one, 8 * J.vs.length)
  /-- The array of slices of spent coins. -/
  two : Owned (reads G.p) (writes G.p) 8 (J.two, 24 * J.vs.length)
  /-- The array of blocks to attach. -/
  three : Owned (reads G.p) (writes G.p) 8 (J.three, 8 * J.ws.length)
  /-- The first list is not long. -/
  few : 24 * J.vs.length ≤ 2 ^ 32
  /-- The second one is not either. -/
  few' : 8 * J.ws.length ≤ 2 ^ 32
  /-- The lists. -/
  lists : SwitchLists G H.base J.down J.up J.ds J.ls J.vs J.ws
  /-- No call changes them. -/
  kept : ∀ r ∈ listRanges J.down J.up J.ds J.ls, r ∈ H.kept

end BtcLean.Impl.ISA.X86.Chain
