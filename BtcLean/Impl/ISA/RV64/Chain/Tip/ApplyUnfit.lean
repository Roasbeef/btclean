import BtcLean.Impl.ISA.RV64.Chain.Tip.ApplyCheck
import BtcLean.Impl.ISA.RV64.Chain.Tip.ApplyDiscard
import BtcLean.Impl.ISA.RV64.Chain.Tip.ApplyFails
import BtcLean.Impl.ISA.RV64.Chain.Tip.ApplyGiveUp
import BtcLean.Impl.ISA.RV64.Chain.Tip.ApplyLogger
import BtcLean.Impl.ISA.RV64.Chain.Tip.ApplyReason

/-!
  # Core's `ConnectTip` on RV64 for a block that the coin check rejects

  Checked claims:
  * `leads_applyUnfit`: from the block at offset 410 the program marks the entry as a failed one,
    writes the log if it is on, returns the memory that it has taken, and returns false.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {C : TipRest H}
  {B : List TipBlock → TipRest H} {K : ChainPlace} {T : TipPlace}
  {fits : List Word → Word → Prop} {lang cell x y d e b t : Word}
  {c k z n : Nat} {m0 m : Memory} {r : Nat → Word} {V : ChainView} {R ts : List (Word × Nat)}

/-- After `ConnectBlock` rejects a block, the program marks the entry as a failed one and returns
false. -/
theorem leads_applyUnfit
    (entry : ApplyEntry p lib H C B K T fits lang cell c m0 r m k z V R ts x y d e)
    (few : n ≤ units 168 + 7 * c) (real : t ≠ 0#64) :
    UnfitNext p lib H C K T fits cell r m m0 k z V R ts e b t (n + 5 * c)
      (Handed H ⟨coreRV64ConnectTipBase, r, m⟩
        (callStack 1048576 r :: (verdictParts T.verdict ts ++ nodeParts K V R)) fun q heap =>
          ∃ i' V' R' E', NodeStep p H C.idle K (applyRoom c z) 1048576 V R
            (verdictParts T.verdict ts) r m
              (Connected p H K T.verdict ⟨k, true, z⟩ V fits e) q heap i' V' R' E') := by
  intro u mid us code regs verdict unfit bad state later
  have room : units 168 + 34 * c + units (48 * (z + 1)) ≤ applyRoom c z := by
    unfold applyRoom
    omega
  refine leads_applyMark entry state later regs verdict bad (by omega)
    fun u mid us W regs verdict failed state later => ?_
  refine leads_applyReason entry state later regs verdict (by omega)
    fun u mid us ln nbs lr rbs regs logger u9 u20 _ u22 name text notes state later => ?_
  refine leads_applyLogger entry state later regs logger (by omega)
    fun u mid regs q9 q20 q22 state still later => ?_
  replace u9 : u 9 = r 2 - 1296#64 := q9.trans u9
  replace u20 : u 20 = r 2 - 1264#64 := q20.trans u20
  replace u22 : u 22 = 9679728#64 := q22.trans u22
  replace name : StringAt p H (r 2 - 1296#64) ln nbs mid :=
    name.settled (still.copies (r 2 - 1296#64, 32) (by simp [failOwn]))
      fun a j pos nonzero mem => still.blocks a j pos nonzero (by simp [failOwn, mem])
  replace text : StringAt p H (r 2 - 1264#64) lr rbs mid :=
    text.settled (still.copies (r 2 - 1264#64, 32) (by simp [failOwn]))
      fun a j pos nonzero mem => still.blocks a j pos nonzero (by simp [failOwn, mem])
  replace notes : LogNotes r mid := by
    have ⟨one, two, three, four⟩ := notes
    have copy := still.copies (applyWords r) (by simp [failOwn])
    have copy : Copy _ mid (r 2 - 1744#64) (r 2 - 1744#64) 416 := copy
    exact ⟨by rv_fact, by rv_fact, by rv_fact, by rv_fact⟩
  clear still
  refine ⟨?_, leads_applyDiscard entry state later regs u9 u20 name text (by omega)
    fun u mid regs state later => leads_applyGiveUp entry state later regs real failed bad unfit
      (by omega)⟩
  refine leads_applyStream entry state later regs u9 u20 u22 name text notes (by omega)
    fun u mid cn cs sbs regs u8 u9 u20 u21 copied stream empty name text notes state later => ?_
  refine leads_applyDrop entry state later regs u8 u9 u20 u21 copied stream empty name text notes
    (by omega) fun u mid es regs u8 u9 u20 logger message name text notes state later => ?_
  refine leads_applyWrite entry state later regs u8 u9 u20 logger message name text notes
    (by omega) fun u mid regs u9 u20 name text state later => ?_
  exact leads_applyDiscard entry state later regs u9 u20 name text (by omega)
    fun u mid regs state later => leads_applyGiveUp entry state later regs real failed bad unfit
      (by omega)

end BtcLean.Impl.ISA.RV64.Chain
