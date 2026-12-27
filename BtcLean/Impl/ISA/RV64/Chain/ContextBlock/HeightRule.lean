import BtcLean.Impl.ISA.RV64.Chain.ContextBlock.Gate
import BtcLean.Impl.ISA.RV64.Chain.ContextBlock.Height
import BtcLean.Impl.ISA.RV64.Chain.ContextBlock.HeightCheck
import BtcLean.Impl.ISA.RV64.Chain.ContextBlock.Refuse

/-!
  # The rule for the coinbase height in ContextualCheckBlock of Core on RV64

  Checked claims:
  * `heightRule`: the function rejects exactly the blocks whose first script does not start with
    the height.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.ContextBlock

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {m heap : Memory}
  {r u : Nat → Word} {cell a n : Word} {b : BtcLean.Block} {P : ChainParams} {rest : Branch}
  {c : Nat} {post : State → Prop}

/-- The function checks the start of the first script. -/
theorem startsWith (site : Site p H P a rest b r m) (cover : CheckWitness.RejectCover p lib H)
    (moves : lib.Covers (moveLibrary p))
    (space : ∃ k, H.room m (k + (c + 10)))
    (stage : Stage p lib H cell (.ofNat 64 rest.length) c r m u heap)
    (bad : ¬coinbaseHeightPrefix rest.length <+: b.firstScriptSig → ∀ u heap,
      Halted p lib H cell (c + 10) 0#64 r m u heap → RejectedState p H (r 11) 1#64 m heap →
      Leads p lib ⟨coreRV64ContextualCheckBlockBase + 330#64, u, heap⟩ post)
    (good : coinbaseHeightPrefix rest.length <+: b.firstScriptSig → ∀ u heap,
      Stage p lib H cell (r 2 - 664#64) (c + 6) r m u heap →
      u 14 = BitVec.ofNat 64 rest.length → u 15 = a →
      Leads p lib ⟨coreRV64ContextualCheckBlockBase + 714#64, u, heap⟩ post) :
    Leads p lib ⟨coreRV64ContextualCheckBlockBase + 428#64, u, heap⟩ post := by
  have ⟨u2, u8, u9, u18, u19, u20, u21, kept⟩ := stage.regs
  obtain ⟨v, t, i, found⟩ := first_input site.txs site.some site.spends
  have room : ∃ j, H.room heap (j + 6) := stage.step.left (space.imp fun k all =>
    room_fewer (n := 4) (by
      rwa [show k + (c + 10) = k + (c + 6) + 4 from by omega] at all))
  refine height (m := heap) site.stack (stage.step.owned site.stackTaken) cover.heaps moves room
    site.low stage.saved.host stage.saved.code u2 u8 (fun _ _ => rfl) fun u mid now => ?_
  have some : 0 < (coinbaseHeightPrefix rest.length).length :=
    List.length_pos_iff.mpr (coinbaseHeightPrefix_ne_nil _)
  refine copyExpected site.stack site.stackTaken site.stateGap stage now some
    fun u fin stage text u24 => ?_
  refine checkHeight site.stack stage (found.frozen stage.later) text u24 some now.few
    (fun no u o at_ stage u22 u24 => ?_) fun yes u stage => ?_
  · exact stage.refuse site cover at_ (fun _ => ⟨u22, u24⟩) (space.imp fun k all => by
      rwa [show c + 6 + 4 = c + 10 from by omega]) (bad no)
  · exact heights site stage fun u stage u14 u15 => good yes u fin stage u14 u15

end BtcLean.Impl.ISA.RV64.Chain.ContextBlock
