import BtcLean.Consensus.HeaderChain.Rule
import BtcLean.Impl.ISA.X86.Chain.ContextHeader.Enter

/-!
  # The check of the version in Core on x86-64

  Checked claims:
  * `leads_version`: the function returns true exactly if the version is high
    enough for the height.
-/

namespace BtcLean.Impl.ISA.X86.Chain.ContextHeader

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Frozen)
open BtcLean.Impl.ISA.RV64.Chain (Branch)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {P : HeaderChainParams}
  {fs a : Word} {x last : BlockHeader} {rest : Branch} {m heap : Memory}
  {r u : Nat → Word} {g : Flags}

/-- The verdict about a version. The condition `Q` is that of a rejection. -/
private abbrev Verdict (p : Permissions) (fs : Word) (H : Heap (UserData p))
    (P : HeaderChainParams) (a : Word) (x last : BlockHeader) (rest : Branch)
    (r : Nat → Word) (m : Memory) (Q : Prop) (t : State) : Prop :=
  ¬Q ∧ Midway p fs H P a x last rest r m 744#64 t ∧ t.regs 0 = 1#64 ∨
    Q ∧ Midway p fs H P a x last rest r m 1840#64 t

set_option maxRecDepth 65536 in
/-- The rule from the height `bip65Height` on. -/
private theorem check65 {Q : Prop} (site : Site p H P a x last rest r m)
    (busy : Busy p fs a (rest.length + 1) r m u heap)
    (u2 : u 2 = a) (u0 : u 0 = BitVec.ofNat 64 (rest.length + 1))
    (changed : Changes [(r 4 - 17208#64, 17208)] m heap) (later : Frozen (user p) m heap)
    (why : Q ↔ P.version.bip65Height ≤ rest.length + 1) :
    Leads p lib ⟨coreAMD64ContextualCheckBlockHeaderBase + 441#64, u, g, heap, fs⟩
      (Verdict p fs H P a x last rest r m Q) := by
  have here := site.since changed later
  have stack := site.stack
  have small := site.small
  have ⟨_, heights, _, bip65, _, few⟩ := site.manager.params
  have ⟨shown, fixed⟩ := heights.user
  have df := busy.forward
  have code' := busy.code.header .contextualCheckBlockHeader
  x_run code' 1840 450
  simp only [narrow_ofNat, toInt_small32 few.2.1, toInt_small32 small]
  refine leads_branch (fun bad => ?_) fun good => ?_
  · exact .done (.inr ⟨why.mpr (by omega), rfl, rfl, busy, here, changed, later⟩)
  · x_run code' 744
    exact .done (.inl ⟨fun q => absurd (why.mp q) (by omega), ⟨rfl, rfl, busy.keeps
      (by dsimp only; x_keeps) (by x_fact), here, changed, later⟩, by x_fact⟩)

set_option maxRecDepth 65536 in
/-- The rule from the height `bip66Height` on. -/
private theorem check66 {Q : Prop} (site : Site p H P a x last rest r m)
    (busy : Busy p fs a (rest.length + 1) r m u heap)
    (u2 : u 2 = a) (u0 : u 0 = BitVec.ofNat 64 (rest.length + 1))
    (changed : Changes [(r 4 - 17208#64, 17208)] m heap) (later : Frozen (user p) m heap)
    (why : Q ↔ P.version.bip66Height ≤ rest.length + 1 ∨
      P.version.bip65Height ≤ rest.length + 1) :
    Leads p lib ⟨coreAMD64ContextualCheckBlockHeaderBase + 1828#64, u, g, heap, fs⟩
      (Verdict p fs H P a x last rest r m Q) := by
  have here := site.since changed later
  have stack := site.stack
  have small := site.small
  have ⟨_, heights, _, _, bip66, few⟩ := site.manager.params
  have ⟨shown, fixed⟩ := heights.user
  have code' := busy.code.header .contextualCheckBlockHeader
  x_run code' 1840 441
  simp only [narrow_ofNat, toInt_small32 few.2.2, toInt_small32 small]
  refine leads_branch (fun good => ?_) fun bad => ?_
  · exact check65 site busy u2 u0 changed later (why.trans (by omega))
  · exact .done (.inr ⟨why.mpr (by omega), rfl, rfl, busy, here, changed, later⟩)

set_option maxRecDepth 65536 in
/-- The fifth check. -/
theorem leads_version {ctx : HeaderContext} (site : Site p H P a x last rest r m)
    (busy : Busy p fs a (rest.length + 1) r m u heap)
    (changed : Changes [(r 4 - 17208#64, 17208)] m heap) (later : Frozen (user p) m heap)
    (header : ctx.header = x) (above : ctx.height = rest.length + 1) :
    Leads p lib ⟨coreAMD64ContextualCheckBlockHeaderBase + 391#64, u, g, heap, fs⟩ fun t =>
      P.version.versionRule.Holds ctx ∧ Midway p fs H P a x last rest r m 744#64 t ∧
          t.regs 0 = 1#64 ∨
        ¬P.version.versionRule.Holds ctx ∧ Midway p fs H P a x last rest r m 1840#64 t := by
  have here := site.since changed later
  have stack := site.stack
  have small := site.small
  have ⟨object, version, _, _, _, _, _⟩ := site.header
  have ⟨shown, fixed⟩ := object.user
  have ⟨link1, _, chain, _, params'⟩ := site.manager
  have ⟨shown1, fixed1⟩ := link1.user
  have ⟨_, heights, bip34, _, _, few⟩ := params'
  have ⟨shown2, fixed2⟩ := heights.user
  have ⟨shown3, fixed3⟩ := site.branch.1.links.user
  have height' := site.branch.1.height
  have frame := busy
  obtain ⟨⟨code, u4, u5, df, link, s5, s15, s14, s13, s12, s3, sg⟩, u3, u12, u13, u15, height,
    params⟩ := busy
  have up := count_up (n := rest.length) small
  have up' : BitVec.ofNat 32 rest.length + 1#32 = BitVec.ofNat 32 (rest.length + 1) :=
    (BitVec.ofNat_add _ _).symm
  have value : x.version.toBitVec.toInt = x.signedVersion := rfl
  have two : x.version.toBitVec = 2#32 ↔ x.signedVersion = 2 := by
    rw [← value, ← BitVec.toInt_inj]
    rfl
  have three : x.version.toBitVec = 3#32 ↔ x.signedVersion = 3 := by
    rw [← value, ← BitVec.toInt_inj]
    rfl
  rw [HeaderVersionParams.versionRule_holds_iff, header, above, not_not]
  have code' := code.header .contextualCheckBlockHeader
  x_run code' 1808 403
  rw [value]
  refine leads_branch (fun low => ?_) fun high => ?_
  · x_run code' 1840 1828
    simp only [up]
    simp only [narrow_ofNat, up', toInt_small32 few.1, toInt_small32 small]
    refine leads_branch (fun bad => ?_) fun good => ?_
    · exact .done (.inr ⟨by omega, rfl, rfl, frame.keeps (by dsimp only; x_keeps) (by x_fact),
        here, changed, later⟩)
    · exact check66 site (frame.keeps (by x_keeps) (by x_fact)) (by x_fact) (by x_fact)
        changed later (by omega)
  · x_run code' 412 1920
    simp only [two]
    refine leads_branch (fun same => ?_) fun other => ?_
    · x_run code' 1828
      simp only [up]
      exact check66 site (frame.keeps (by x_keeps) (by x_fact)) (by x_fact) (by x_fact)
        changed later (by omega)
    · x_run code' 744 426
      simp only [three]
      refine leads_branch (fun same => ?_) fun more => ?_
      · x_run code' 441
        simp only [up]
        exact check65 site (frame.keeps (by x_keeps) (by x_fact)) (by x_fact) (by x_fact)
          changed later (by omega)
      · exact .done (.inl ⟨by omega, ⟨rfl, rfl, frame.keeps (by dsimp only; x_keeps)
          (by x_fact), here, changed, later⟩, by x_fact⟩)

end BtcLean.Impl.ISA.X86.Chain.ContextHeader
