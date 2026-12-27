import BtcLean.Impl.ISA.RV64.Chain.Connect.RunFault

/-!
# The loop of `ConnectBlock` after a refusal

Checked claims: none, this module has a definition only.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Consensus (ConnectContext)
open CoreSpend (Data)

/-- The function is in front of the code for a rejection, and it has used at most the room `total`
since it was called. -/
def RunRefused {p : Permissions} {H : Heap (Data p)} (V : CoinView p H) (lib : Library)
    (cell : Word) (r : Nat → Word) (C : ConnectContext) (K : ScriptCaches p H)
    (F : List (Word × Nat)) (m : Memory) (total : Nat) (t : State) : Prop :=
  ∃ fault : RunFault, t.pc = coreRV64ConnectBlockBase + BitVec.ofNat 64 fault.offset ∧
    ∃ a i cost fees coins spent F' o len, spent ≤ total ∧
      RunState V lib cell r C K F m a i cost fees coins spent F' o len t.regs t.mem ∧
        fault.Finds p H r t.regs F m (F' ++ (o.ranges ++ connectStack r :: K.ranges)) t.mem

end BtcLean.Impl.ISA.RV64.Chain
