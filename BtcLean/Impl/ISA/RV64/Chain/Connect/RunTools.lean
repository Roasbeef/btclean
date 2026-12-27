import BtcLean.Consensus.ConnectContext
import BtcLean.Impl.ISA.RV64.Chain.CheckInputs.CheckSite
import BtcLean.Impl.ISA.RV64.Chain.Coins.AddCoins.Site
import BtcLean.Impl.ISA.RV64.Chain.Connect.ScriptSite

/-!
# The functions that the loop of `ConnectBlock` calls

Checked claims: none, this module has a definition only.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Consensus (ConnectContext)
open CoreSpend (Data heapLibrary)
open Wide

variable {p : Permissions} {H : Heap (Data p)}

/-- What the loop needs from the functions that it calls. -/
structure RunTools (V : CoinView p H) (K : ScriptCaches p H) (lib : Library) (r : Nat → Word)
    (C : ConnectContext) (m : Memory) : Prop where
  /-- The allocator. -/
  cover : lib.Covers (heapLibrary H)
  /-- `memmove`. -/
  moves : lib.Covers (moveLibrary p)
  /-- `CheckTxInputs`. -/
  inputs : ChecksInputs V lib m
  /-- `AccessCoin`. -/
  access : AccessesCoins V lib m
  /-- `CheckInputScripts`. -/
  scripts : ChecksScripts V K lib C.flags m
  /-- `AddCoin`. -/
  add : AddsCoins V lib m
  /-- `SpendCoin`. -/
  spend : SpendsCoins V lib m
  /-- The object with the caches for scripts. -/
  place : readLE m (r 10 + 80#64) 8 + 2656#64 = K.place

end BtcLean.Impl.ISA.RV64.Chain
