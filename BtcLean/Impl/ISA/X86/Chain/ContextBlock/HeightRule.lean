import BtcLean.Impl.ISA.X86.Chain.ContextBlock.CopyExpected
import BtcLean.Impl.ISA.X86.Chain.ContextBlock.Dropped
import BtcLean.Impl.ISA.X86.Chain.ContextBlock.Gate
import BtcLean.Impl.ISA.X86.Chain.ContextBlock.Height
import BtcLean.Impl.ISA.X86.Chain.ContextBlock.HeightCheck

/-!
  # The rule for the height in ContextualCheckBlock of Core on x86-64

  Checked claims:
  * `startsWith`: the function rejects exactly the blocks whose first script does not start with
    the height.
-/

namespace BtcLean.Impl.ISA.X86.Chain.ContextBlock

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Branch RejectedState room_fewer)
open BtcLean.Impl.ISA.RV64.Chain.ContextBlock (first_input)
open CheckWitness (WitnessCover)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs a : Word}
  {m heap : Memory} {r u : Nat → Word} {g : Flags} {b : BtcLean.Block} {P : ChainParams}
  {rest : Branch} {c : Nat} {post : State → Prop}

/-- The function checks the start of the first script. -/
theorem startsWith (site : Site p H P a rest b r m) (host : Host p lib fs)
    (cover : WitnessCover p lib H) (space : ∃ k, H.room m (k + (c + 10)))
    (stage : Stage p H fs (.ofNat 64 rest.length) c r m u heap)
    (bad : ¬coinbaseHeightPrefix rest.length <+: b.firstScriptSig → ∀ u g heap,
      Halted p H fs (c + 10) 0#64 r m u heap → RejectedState (user p) H (r 6) 1#64 m heap →
      Leads p lib ⟨coreAMD64ContextualCheckBlockBase + 395#64, u, g, heap, fs⟩ post)
    (good : coinbaseHeightPrefix rest.length <+: b.firstScriptSig → ∀ n u g heap,
      Stage p H fs n (c + 6) r m u heap → u 2 = BitVec.ofNat 64 rest.length → u 0 = a →
      Leads p lib ⟨coreAMD64ContextualCheckBlockBase + 634#64, u, g, heap, fs⟩ post) :
    Leads p lib ⟨coreAMD64ContextualCheckBlockBase + 484#64, u, g, heap, fs⟩ post := by
  have ⟨u3, u4, u5, u12, df⟩ := stage.regs
  obtain ⟨v, t, i, found⟩ := first_input site.txs site.some site.spends
  have room : ∃ j, H.room heap (j + 6) := stage.step.left (space.imp fun k all =>
    room_fewer (n := 4) (by
      rwa [show k + (c + 10) = k + (c + 6) + 4 from by omega] at all))
  refine height (m := heap) host cover.heaps site.stack (stage.step.owned site.stackTaken) room
    site.low ⟨stage.saved.code, stage.index, stage.manager, u4, u5, u12, df⟩ u3
    fun u g mid now => ?_
  have some : 0 < (coinbaseHeightPrefix rest.length).length :=
    List.length_pos_iff.mpr (coinbaseHeightPrefix_ne_nil _)
  have few := now.few
  refine copyExpected host site.stack site.stackTaken site.stateGap stage now some
    fun u g fin stage text u14 => ?_
  refine checkHeight site.stack stage (found.frozen stage.later) text u14 some few
    (fun no n u g o at_ stage u13 u14 => ?_) fun yes n u g stage => ?_
  · refine stage.refuse site host cover at_ (fun _ => ⟨?_, u14⟩) (space.imp fun k all => by
      rwa [show c + 6 + 4 = c + 10 from by omega]) (bad no)
    rw [u13]
    exact BitVec.le_def.mpr (by rw [toNat_small (by omega)]; exact few)
  · exact heights site host stage fun u g stage u2 u0 => good yes n u g fin stage u2 u0

end BtcLean.Impl.ISA.X86.Chain.ContextBlock
