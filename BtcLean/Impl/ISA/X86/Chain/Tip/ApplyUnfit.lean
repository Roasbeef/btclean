import BtcLean.Impl.ISA.X86.Chain.Tip.ApplyDiscard
import BtcLean.Impl.ISA.X86.Chain.Tip.ApplyDrop
import BtcLean.Impl.ISA.X86.Chain.Tip.ApplyFails
import BtcLean.Impl.ISA.X86.Chain.Tip.ApplyGiveUp
import BtcLean.Impl.ISA.X86.Chain.Tip.ApplyLogger
import BtcLean.Impl.ISA.X86.Chain.Tip.ApplyReason
import BtcLean.Impl.ISA.X86.Chain.Tip.ApplyStream
import BtcLean.Impl.ISA.X86.Chain.Tip.ApplyWrite

/-!
  # A rejected block in Core's `ConnectTip` on x86-64

  Checked claims:
  * `leads_applyUnfit`: if `ConnectBlock` rejects the block, the program marks it, writes a
    message to the log if the log is on, and returns false with the active chain as before.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain hiding callStack CallReady ApplyCalls TipRun TipState TipReady
  TipTurns TipDoes
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {C : TipRest H}
  {B : List TipBlock → TipRest H} {K : ChainPlace} {T : TipPlace}
  {fits : List Word → Word → Prop} {lang fs x y d e b t : Word}
  {c k z n : Nat} {m0 m : Memory} {r : Nat → Word} {g0 : Flags}
  {V : ChainView} {R ts : List (Word × Nat)}

/-- The whole path for a rejected block. -/
theorem leads_applyUnfit
    (entry : ApplyEntry p lib H C B K T fits lang fs c m0 r m k z V R ts x y d e)
    (few : n ≤ units 128 + 7 * c) (real : t ≠ 0#64) :
    UnfitNext p lib H C K T fits fs r m k z V R ts e b t (n + 4 * c)
      (Handed H ⟨coreAMD64ConnectTipBase, r, g0, m, fs⟩
        (callStack 1048576 r :: (verdictParts T.verdict ts ++ nodeParts K V R)) fun q heap =>
          ∃ i' V' R' E', NodeStep (user p) H C.idle K (applyRoom c z) 1048576 V R
            (verdictParts T.verdict ts) (stackTop r) m
              (Connected p H K T.verdict ⟨k, true, z⟩ V fits e) q heap i' V' R' E') := by
  intro u g mid us code u4 kept u15 unfit bad state
  have room : units 128 + 27 * c ≤ applyRoom c z := by
    unfold applyRoom
    omega
  refine leads_applyMark entry state kept u4 bad (by omega)
    fun u g mid us W u4' same kept failed state => ?_
  replace u15 : u 15 = (applyView r).1 := same.trans u15
  refine leads_applyReason entry state kept u4' u15 (by omega)
    fun u g mid us ln nbs lr rbs regs logger u12 u13 u14 spilled name text state => ?_
  refine leads_applyLogger entry state regs logger (by omega) name text spilled
    fun u g mid regs v12 v13 v14 spilled name text state => ?_
  replace u12 : u 12 = 14#64 := v12.trans u12
  replace u13 : u 13 = 12675033#64 := v13.trans u13
  replace u14 : u 14 = r 4 - 1256#64 := v14.trans u14
  refine ⟨?_, leads_applyDiscard entry state regs u14 spilled name text
    fun u g mid regs state =>
      leads_applyGiveUp entry state regs real failed bad unfit (by omega)⟩
  refine leads_applyStream entry state regs u12 u13 u14 spilled name text (by omega)
    fun u g mid cn cs sbs regs u12 u13 u14 copied sso spilled string stream empty name text
      state => ?_
  refine leads_applyDrop entry state regs u12 u13 u14 copied sso string stream spilled empty name
    text (by omega) fun u g mid es regs u12 u13 u14 sso spilled message name text state => ?_
  refine leads_applyWrite entry state regs u12 u13 u14 sso spilled message name text (by omega)
    fun u g mid regs u14 spilled name text state => ?_
  exact leads_applyDiscard entry state regs u14 spilled name text fun u g mid regs state =>
    leads_applyGiveUp entry state regs real failed bad unfit (by omega)

end BtcLean.Impl.ISA.X86.Chain
