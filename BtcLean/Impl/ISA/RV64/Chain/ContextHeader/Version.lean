import BtcLean.Consensus.HeaderChain.Rule
import BtcLean.Impl.ISA.RV64.Chain.ContextHeader.Busy

/-!
  # The check of the version in Core on RV64

  Checked claims:
  * `leads_version`: the function returns true exactly if the version is high
    enough for the height.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.ContextHeader

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {P : HeaderChainParams}
  {cell a : Word} {x last : BlockHeader} {rest : Branch} {m heap : Memory}
  {r u : Nat → Word}

/-- The verdict about a version. The condition `Q` is that of a rejection. -/
private abbrev Verdict (p : Permissions) (lib : Library) (H : Heap (Data p))
    (P : HeaderChainParams) (cell a : Word) (x last : BlockHeader) (rest : Branch)
    (r : Nat → Word) (m : Memory) (Q : Prop) (t : State) : Prop :=
  ¬Q ∧ Midway p lib H P cell a x last rest r m 536#64 t ∧ t.regs 8 = 1#64 ∨
    Q ∧ Midway p lib H P cell a x last rest r m 1326#64 t ∧ t.regs 22 = r 2 - 480#64

set_option maxRecDepth 65536 in
/-- The rule from the height `bip65Height` on. -/
private theorem check65 {Q : Prop} (site : Site p H P a x last rest r m)
    (busy : Busy p lib cell a (rest.length + 1) r u heap) (u22 : u 22 = r 2 - 480#64)
    (u14 : u 14 = a) (u15 : u 15 = BitVec.ofNat 64 (rest.length + 1))
    (changed : Changes [(r 2 - 17248#64, 17248)] m heap) (later : Later p m heap)
    (why : Q ↔ P.version.bip65Height ≤ rest.length + 1) :
    Leads p lib ⟨coreRV64ContextualCheckBlockHeaderBase + 298#64, u, heap⟩
      (Verdict p lib H P cell a x last rest r m Q) := by
  have here := site.since (.changes changed (by simpa using site.stackTaken)) later
  have stack := site.stack
  have small := site.small
  have ⟨_, ⟨shown, fixed⟩, _, bip65, _, few⟩ := site.manager.params
  have code' := busy.code.header .contextualCheckBlockHeader
  rv_run code' 1326 304
  rw [narrow_ofNat, signed_small few.2.1, toInt_small (by omega), toInt_small (by omega)]
  refine leads_branch (fun bad => ?_) fun good => ?_
  · exact .done (.inr ⟨why.mpr (by omega), ⟨rfl, busy.keeps (by dsimp only; rv_keeps), here,
      changed, later⟩, by rv_fact⟩)
  · rv_run code' 536
    exact .done (.inl ⟨fun q => absurd (why.mp q) (by omega), ⟨rfl, busy.keeps
      (by dsimp only; rv_keeps), here, changed, later⟩, by rv_fact⟩)

set_option maxRecDepth 65536 in
/-- The rule from the height `bip66Height` on. -/
private theorem check66 {Q : Prop} (site : Site p H P a x last rest r m)
    (busy : Busy p lib cell a (rest.length + 1) r u heap) (u22 : u 22 = r 2 - 480#64)
    (u14 : u 14 = a) (u15 : u 15 = BitVec.ofNat 64 (rest.length + 1))
    (changed : Changes [(r 2 - 17248#64, 17248)] m heap) (later : Later p m heap)
    (why : Q ↔ P.version.bip66Height ≤ rest.length + 1 ∨
      P.version.bip65Height ≤ rest.length + 1) :
    Leads p lib ⟨coreRV64ContextualCheckBlockHeaderBase + 1318#64, u, heap⟩
      (Verdict p lib H P cell a x last rest r m Q) := by
  have here := site.since (.changes changed (by simpa using site.stackTaken)) later
  have stack := site.stack
  have small := site.small
  have ⟨_, ⟨shown, fixed⟩, _, _, bip66, few⟩ := site.manager.params
  have code' := busy.code.header .contextualCheckBlockHeader
  rv_run code' 1326 298
  rw [narrow_ofNat, signed_small few.2.2, toInt_small (by omega), toInt_small (by omega)]
  refine leads_branch (fun good => ?_) fun bad => ?_
  · exact check65 site (busy.keeps (by rv_keeps)) (by rv_fact) (by rv_fact) (by rv_fact) changed
      later
      (why.trans (by omega))
  · exact .done (.inr ⟨why.mpr (by omega), ⟨rfl, busy.keeps (by dsimp only; rv_keeps), here,
      changed, later⟩, by rv_fact⟩)

set_option maxRecDepth 65536 in
/-- The fifth check. -/
theorem leads_version {ctx : HeaderContext} (site : Site p H P a x last rest r m)
    (busy : Busy p lib cell a (rest.length + 1) r u heap) (u22 : u 22 = r 2 - 480#64)
    (changed : Changes [(r 2 - 17248#64, 17248)] m heap) (later : Later p m heap)
    (header : ctx.header = x) (above : ctx.height = rest.length + 1) :
    Leads p lib ⟨coreRV64ContextualCheckBlockHeaderBase + 266#64, u, heap⟩ fun t =>
      P.version.versionRule.Holds ctx ∧ Midway p lib H P cell a x last rest r m 536#64 t ∧
          t.regs 8 = 1#64 ∨
        ¬P.version.versionRule.Holds ctx ∧ Midway p lib H P cell a x last rest r m 1326#64 t ∧
          t.regs 22 = r 2 - 480#64 := by
  have here := site.since (.changes changed (by simpa using site.stackTaken)) later
  have stack := site.stack
  have small := site.small
  have ⟨⟨shown, fixed⟩, version, _, _, _, _, _⟩ := site.header
  have ⟨⟨shown1, fixed1⟩, _, chain, _, params⟩ := site.manager
  have ⟨_, ⟨shown2, fixed2⟩, bip34, _, _, few⟩ := params
  have ⟨shown3, fixed3⟩ := site.branch.1.links
  have height' := site.branch.1.height
  have frame := busy
  obtain ⟨⟨host, code, u2, u23, kept, _⟩, u9, u18, u19, u21, u24, height⟩ := busy
  have up := count_up (a := rest.length) (b := 1) small
  have value : (x.version.toBitVec.signExtend 64).toInt = x.signedVersion :=
    BitVec.toInt_signExtend_of_le (by decide)
  have two : x.version.toBitVec.signExtend 64 = 2#64 ↔ x.signedVersion = 2 := by
    rw [← value, ← BitVec.toInt_inj]
    rfl
  have three : x.version.toBitVec.signExtend 64 = 3#64 ↔ x.signedVersion = 3 := by
    rw [← value, ← BitVec.toInt_inj]
    rfl
  rw [HeaderVersionParams.versionRule_holds_iff, header, above, not_not]
  have code' := code.header .contextualCheckBlockHeader
  rv_run code' 1304 276
  rw [value]
  refine leads_branch (fun low => ?_) fun high => ?_
  · rv_run code' 1326 1318
    rw [narrow_ofNat, signed_small few.1, narrow_ofNat, signed_small (by omega), up,
      toInt_small (by omega), toInt_small (by omega)]
    refine leads_branch (fun bad => ?_) fun good => ?_
    · exact .done (.inr ⟨by omega, ⟨rfl, frame.keeps (by dsimp only; rv_keeps), here, changed,
        later⟩, by rv_fact⟩)
    · exact check66 site (frame.keeps (by rv_keeps)) (by rv_fact) (by rv_fact) (by rv_fact)
        changed later (by omega)
  · rv_run code'
    simp only [two]
    refine leads_branch (fun same => ?_) fun other => ?_
    · rv_run code' 1318
      rw [narrow_ofNat, signed_small (by omega), up]
      exact check66 site (frame.keeps (by rv_keeps)) (by rv_fact) (by rv_fact) (by rv_fact)
        changed later (by omega)
    · rv_run code' 536 290
      simp only [three]
      refine leads_branch (fun same => ?_) fun more => ?_
      · rv_run code' 298
        rw [narrow_ofNat, signed_small (by omega), up]
        exact check65 site (frame.keeps (by rv_keeps)) (by rv_fact) (by rv_fact) (by rv_fact)
          changed later (by omega)
      · exact .done (.inl ⟨by omega, ⟨rfl, frame.keeps (by dsimp only; rv_keeps), here, changed,
          later⟩, by rv_fact⟩)

end BtcLean.Impl.ISA.RV64.Chain.ContextHeader
