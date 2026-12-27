import BtcLean.Impl.ISA.BlockImages.CoreConnectRV64
import BtcLean.Impl.ISA.RV64.Chain.BlockIndex
import BtcLean.Impl.ISA.RV64.Chain.FlagParamsAt

/-!
  # The frame of `GetBlockScriptFlags` in Core on RV64
-/

namespace BtcLean.Impl.ISA.RV64.Chain.ScriptFlags

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

/-- The frame of the function. -/
structure Frame (p : Permissions) (lib : Library) (cell : Word) (r : Nat → Word)
    (m : Memory) (e : Word × BlockHeader) (rest : Branch) (a : Word) (c : ScriptFlagParams)
    (t : FlagTree) (u : Nat → Word) (heap : Memory) : Prop where
  /-- The guard and the library. -/
  host : Host p lib cell heap
  /-- The code. -/
  code : Linked p CoreConnectRV64.image heap
  /-- Bytes that are not writable have their first values. -/
  still : Frozen p m heap
  /-- The block. -/
  entry : EntryAt p e.1 e.2 rest m
  /-- The parameters. -/
  params : FlagParamsAt p a c t m
  /-- The return address is even. -/
  link : (r 1).toNat % 2 = 0
  /-- The stack. -/
  stack : Owned p.readable p.writable 16 (r 2 - 4176#64, 4176)
  /-- The stack pointer. -/
  u2 : u 2 = r 2 - 80#64
  /-- The address of the hash. -/
  u9 : readLE m e.1 8 = u 9
  /-- The parameters. -/
  u19 : u 19 = a
  /-- The block. -/
  u20 : u 20 = e.1
  /-- The address of the guard. -/
  u21 : u 21 = cell
  /-- The header of the map. -/
  u22 : u 22 = a + 48#64
  /-- The registers that the function does not use. -/
  kept : Keeps [3, 4, 23, 24, 25, 26, 27] u r
  /-- The return address. -/
  s1 : readLE heap (r 2 - 8#64) 8 = r 1
  /-- The caller's register 8. -/
  s8 : readLE heap (r 2 - 16#64) 8 = r 8
  /-- The caller's register 9. -/
  s9 : readLE heap (r 2 - 24#64) 8 = r 9
  /-- The caller's register 18. -/
  s18 : readLE heap (r 2 - 32#64) 8 = r 18
  /-- The caller's register 19. -/
  s19 : readLE heap (r 2 - 40#64) 8 = r 19
  /-- The caller's register 20. -/
  s20 : readLE heap (r 2 - 48#64) 8 = r 20
  /-- The caller's register 21. -/
  s21 : readLE heap (r 2 - 56#64) 8 = r 21
  /-- The caller's register 22. -/
  s22 : readLE heap (r 2 - 64#64) 8 = r 22
  /-- The copy of the guard. -/
  sg : readLE heap (r 2 - 72#64) 8 = readLE heap cell 8
  /-- The changed memory. -/
  changes : Changes [(r 2 - 4176#64, 4176)] m heap

end BtcLean.Impl.ISA.RV64.Chain.ScriptFlags
