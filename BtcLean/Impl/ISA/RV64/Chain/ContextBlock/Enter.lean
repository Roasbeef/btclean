import BtcLean.Impl.ISA.RV64.Chain.ContextBlock.Frame
import BtcLean.Impl.ISA.RV64.Chain.ContextBlock.Waiting

/-!
  # The start of ContextualCheckBlock in Core on RV64

  Checked claims:
  * `enter`: the function saves the registers. From the activation of BIP 113 on it
    collects the block times for the median, and else it takes the time of the header.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.ContextBlock

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {m heap : Memory}
  {r u q : Nat → Word} {cell a : Word} {b : BtcLean.Block} {P : ChainParams} {rest : Branch}
  {post : State → Prop}

/-- The registers of a stage. -/
local macro "registers" : tactic => `(tactic|
  (constructor
   case kept => rv_keeps
   all_goals rv_fact))

set_option maxRecDepth 65536 in
/-- The first instructions. -/
theorem enter (site : Site p H P a rest b r m) (host : Host p lib cell m)
    (code : Linked p CoreBlockRV64.image m)
    (early : rest.length < P.scriptFlags.checkSequenceVerifyHeight → ∀ u heap s,
      Stage p lib H cell (.ofNat 64 rest.length) 0 r m u heap →
      Waiting p b.header.time.toNat s b.txs.val u heap →
      Leads p lib ⟨coreRV64ContextualCheckBlockBase + 216#64, u, heap⟩ post)
    (late : P.scriptFlags.checkSequenceVerifyHeight ≤ rest.length → ∀ u heap,
      Stage p lib H cell (.ofNat 64 rest.length) 0 r m u heap → rest ≠ [] → u 15 = r 13 →
      u 13 = r 2 - 592#64 → u 23 = r 2 - 504#64 → u 24 = r 2 - 504#64 →
      Leads p lib ⟨coreRV64ContextualCheckBlockBase + 122#64, u, heap⟩ post) :
    Leads p lib ⟨coreRV64ContextualCheckBlockBase, r, m⟩ post := by
  have stack := site.stack
  have stackTaken := site.stackTaken
  have stateGap := site.stateGap
  have low := site.low
  have ⟨⟨shown1, fixed1⟩, chain, params⟩ := site.manager
  have ⟨⟨shown2, fixed2⟩, bip34, csv, segwit, small⟩ := params
  have ⟨⟨shown3, fixed3⟩, _, _, _, time, _, _⟩ := site.header
  obtain ⟨⟨shown, fixed⟩, start, first, last, room, rows⟩ := site.txs
  have still := fun (heap : Memory) (keep : Later p m heap) => rows.frozen keep
  clear rows
  have code' := code .contextualCheckBlock
  have host' := host
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes⟩ := host'
  have later : Later p m m := .refl
  simp only [BitVec.add_assoc, addLiterals] at last
  rv_run code'
  refine leads_pause (known := fun fin => Saved p lib cell r fin ∧
    Changes [(r 2 - 17488#64, 17488)] m fin ∧ Later p m fin)
    ⟨?_, by region, by assumption⟩ ?_
  · constructor <;> rv_fact
  clear code' keep
  rintro fin ⟨saved, stores, later⟩
  have step : Since H [] (ranges r) 0 m fin :=
    (Since.changes stores (by simpa using stackTaken)).parts (by simpa using .inr .refl)
  have fresh := site.state.since (Since.changes (H := H) stores (by simpa using stackTaken))
    (by simpa using stateGap)
  have rows := still fin later
  have code' := saved.code .contextualCheckBlock
  have stage (w : Nat → Word) (regs : Regs cell (.ofNat 64 rest.length) r w) :
      Stage p lib H cell (.ofNat 64 rest.length) 0 r m w fin :=
    ⟨saved, regs, later, step, fresh⟩
  clear stage
  have csv : readLE fin (a + 132#64) 4 =
    BitVec.ofNat 64 P.scriptFlags.checkSequenceVerifyHeight
      := (site.manager.params.frozen later).csv
  have time : readLE fin (r 10 + 68#64) 4 = b.header.time.toBitVec.setWidth 64 :=
    (site.header.frozen later).time
  have ends : start + BitVec.ofNat 64 (16 * b.txs.val.length) ≠ start := by
    obtain ⟨x, xs, txs⟩ := List.exists_cons_of_ne_nil site.some
    rw [txs] at room ⊢
    exact some_rows (by decide) room
  have value : b.header.time.toBitVec.setWidth 64 = BitVec.ofNat 64 b.header.time.toNat :=
    (BitVec.ofNat_toNat 64 b.header.time.toBitVec).symm
  rcases rest with _ | ⟨e, rest⟩
  · refine leads_branch (fun _ => ?_) fun no => absurd site.tip no
    rv_run code' 216
    have some : ¬(BitVec.ofNat 64 P.scriptFlags.checkSequenceVerifyHeight).toInt ≤ 0 := by
      have := site.first rfl
      rw [toInt_small (by omega)]
      omega
    rw [narrow_ofNat, signed_small small.2.1]
    refine leads_branch (fun no => absurd no some) fun _ => ?_
    rv_run code' 216
    refine leads_branch (fun yes => absurd yes ends) fun _ => ?_
    refine early (site.first rfl) _ fin start ⟨saved, ?_, later, step, fresh⟩
      ⟨?_, ?_, ?_, room, rows⟩
    · registers
      rfl
    · rv_fact
    · rv_fact
      exact value
    · rv_fact
  · have entry := site.branch.1
    have ⟨shown4, fixed4⟩ := entry.links
    have height := entry.height
    have live := saved.host.live (a := e.1) (by region)
    have tip : r 13 = e.1 := site.tip
    refine leads_branch (fun yes => absurd (tip ▸ yes) live) fun _ => ?_
    rv_run code' 216 122
    change rest.length + 1 < 2 ^ 31 at low
    rw [narrow_ofNat, signed_small (by omega), count_up low, narrow_ofNat, signed_small small.2.1,
      toInt_small (by omega), toInt_small (by omega)]
    refine leads_branch (fun soon => ?_) fun no => ?_
    · rv_run code' 216
      refine leads_branch (fun yes => absurd yes ends) fun _ => ?_
      refine early (Int.ofNat_lt.mp soon) _ fin start ⟨saved, ?_, later, step, fresh⟩
        ⟨?_, ?_, ?_, room, rows⟩
      · registers
        rfl
      · rv_fact
      · rv_fact
        exact value
      · rv_fact
    · rv_run code' 122
      refine late (Nat.not_lt.mp fun lt => no (Int.ofNat_lt.mpr lt)) _ fin
        ⟨saved, ?_, later, step, fresh⟩ (by simp) ?_ ?_ ?_ ?_
      · registers
        rfl
      all_goals rv_fact

end BtcLean.Impl.ISA.RV64.Chain.ContextBlock
