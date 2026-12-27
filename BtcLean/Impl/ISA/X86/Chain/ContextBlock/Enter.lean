import BtcLean.Impl.ISA.X86.Chain.ContextBlock.Frame
import BtcLean.Impl.ISA.X86.Chain.ContextBlock.Waiting
import BtcLean.Impl.ISA.X86.Chain.Numbers
import BtcLean.Impl.ISA.X86.Chain.Objects

/-!
  # The start of ContextualCheckBlock of Core on x86-64

  Checked claims:
  * `enter`: the function saves the registers. From the activation of BIP 113 on it
    collects the block times for the median, and else it takes the time of the header.
-/

namespace BtcLean.Impl.ISA.X86.Chain.ContextBlock

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Branch Later Since fixed_copy some_rows taken_part)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs a : Word} {m : Memory}
  {r : Nat → Word} {f : Flags} {b : BtcLean.Block} {P : ChainParams} {rest : Branch}
  {post : State → Prop}

/-- The registers of a stage. -/
local macro "registers" : tactic => `(tactic| (constructor <;> x_fact))

set_option maxRecDepth 65536 in
/-- The first instructions. -/
theorem enter (site : Site p H P a rest b r m) (host : Host p lib fs)
    (code : Linked p CoreBlockAMD64.image m)
    (early : rest.length < P.scriptFlags.checkSequenceVerifyHeight → ∀ u g heap s,
      Stage p H fs (.ofNat 64 rest.length) 0 r m u heap →
      Waiting p b.header.time.toNat s b.txs.val u heap →
      Leads p lib ⟨coreAMD64ContextualCheckBlockBase + 269#64, u, g, heap, fs⟩ post)
    (late : P.scriptFlags.checkSequenceVerifyHeight ≤ rest.length → ∀ u g heap,
      Stage p H fs (.ofNat 64 rest.length) 0 r m u heap → rest ≠ [] → u 0 = r 1 →
      u 2 = 0#64 → u 13 = r 4 - 448#64 → u 14 = r 4 - 448#64 →
      Leads p lib ⟨coreAMD64ContextualCheckBlockBase + 112#64, u, g, heap, fs⟩ post) :
    Leads p lib ⟨coreAMD64ContextualCheckBlockBase, r, f, m, fs⟩ post := by
  have stack := site.stack
  have stackTaken := site.stackTaken
  have stateGap := site.stateGap
  have low := site.low
  have df := site.df
  have ⟨link1, chain, params⟩ := site.manager
  have ⟨shown1, fixed1⟩ := link1.user
  have ⟨heights, bip34, csv, segwit, small⟩ := params
  have ⟨shown2, fixed2⟩ := heights.user
  have ⟨object, _, _, _, time, _, _⟩ := site.header
  have ⟨shown3, fixed3⟩ := object.user
  obtain ⟨⟨shown, fixed⟩, start, first, last, room, rows⟩ := site.txs
  change Shown (reads p) 8 _ at shown
  change Fixed (writes p) _ at fixed
  have still := fun (heap : Memory) (keep : Later (user p) m heap) => rows.frozen keep
  clear rows
  have code' := code .contextualCheckBlock
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have later : Later (user p) m m := .refl
  simp only [BitVec.add_assoc, addLiterals] at last
  x_run code' 75 584
  refine leads_pause (known := fun fin => InsertSaved p fs r m fin ∧
    Changes [(r 4 - 17544#64, 17544)] m fin ∧ Later (user p) m fin ∧
    readLE fin (r 4 - 800#64) 8 = r 1 ∧ readLE fin (r 4 - 792#64) 8 = r 2)
    ⟨?_, by region, by assumption, by x_fact, by x_fact⟩ ?_
  · constructor <;> x_fact
  clear code' code later
  rintro fin ⟨saved, stores, later, index, manager⟩
  have own : Since H [] [(r 4 - 17544#64, 17544)] 0 m fin :=
    .changes stores (by simpa using taken_part stackTaken (.head (by decide)))
  have step : Since H [] (ranges r) 0 m fin := own.parts (by simpa using .inr .refl)
  have fresh := site.state.since own (by simpa using stateGap.mono (.head (by decide)))
  have rows := still fin later
  have code' := saved.code .contextualCheckBlock
  have now (w : Nat → Word) (regs : Regs (.ofNat 64 rest.length) r w) :
      Stage p H fs (.ofNat 64 rest.length) 0 r m w fin :=
    ⟨saved, regs, index, manager, later, step, fresh⟩
  have time : readLE fin (r 7 + 68#64) 4 = b.header.time.toBitVec.setWidth 64 :=
    (site.header.frozen later).time
  have ends : start + BitVec.ofNat 64 (16 * b.txs.val.length) ≠ start := by
    obtain ⟨x, xs, txs⟩ := List.exists_cons_of_ne_nil site.some
    rw [txs] at room ⊢
    exact some_rows (by decide) room
  have value : b.header.time.toBitVec.setWidth 64 = BitVec.ofNat 64 b.header.time.toNat :=
    (BitVec.ofNat_toNat 64 b.header.time.toBitVec).symm
  have cells := fixed_copy later fixed
  replace first : readLE fin (r 7 + 80#64) 8 = start := by x_fact
  replace last : readLE fin (r 7 + 88#64) 8 = start + BitVec.ofNat 64 (16 * b.txs.val.length) := by
    x_fact
  clear saved stores fresh own step still cells
  rcases rest with _ | ⟨e, rest⟩
  · refine leads_branch (fun _ => ?_) fun no => absurd site.tip no
    x_run code' 269
    have some := site.first rfl
    rw [narrow_ofNat, toInt_small32 small.2.1]
    refine leads_branch (fun no => absurd no (by omega)) fun _ => ?_
    x_run code' 269
    refine leads_branch (fun yes => absurd yes ends) fun _ => ?_
    refine early some _ _ fin start (now _ (by registers; rfl)) ⟨?_, ?_, ?_, room, rows⟩
    · x_fact
    · x_fact
    · x_fact
  · have entry := site.branch.1
    have ⟨shown4, fixed4⟩ := entry.links.user
    have height := (entry.frozen later).height
    have live := host.live (a := e.1) (by region)
    have tip : r 1 = e.1 := site.tip
    refine leads_branch (fun yes => absurd (tip ▸ yes) live) fun _ => ?_
    x_run code' 89 224
    change rest.length + 1 < 2 ^ 31 at low
    have up : (BitVec.ofNat 64 rest.length + 1#64).setWidth 32 =
        BitVec.ofNat 32 (rest.length + 1) := by
      rw [show BitVec.ofNat 64 rest.length + 1#64 = BitVec.ofNat 64 (rest.length + 1) from
        (BitVec.ofNat_add ..).symm, narrow_ofNat]
    simp only [narrow_ofNat, wide_small (show rest.length < 2 ^ 32 by omega)] at up ⊢
    rw [up, toInt_small32 low, toInt_small32 small.2.1, wide_small (by omega)]
    refine leads_branch (fun soon => ?_) fun no => ?_
    · x_run code' 269
      refine leads_branch (fun yes => absurd yes ends) fun _ => ?_
      refine early (Int.ofNat_lt.mp soon) _ _ fin start (now _ (by registers; rfl))
        ⟨?_, ?_, ?_, room, rows⟩
      · x_fact
      · x_fact
      · x_fact
    · x_run code' 112
      refine late (Nat.not_lt.mp fun lt => no (Int.ofNat_lt.mpr lt)) _ _ fin
        (now _ (by registers; rfl)) (by simp) ?_ ?_ ?_ ?_
      all_goals x_fact

end BtcLean.Impl.ISA.X86.Chain.ContextBlock
