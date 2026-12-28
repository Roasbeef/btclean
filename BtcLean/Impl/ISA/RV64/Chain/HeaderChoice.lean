import BtcLean.Consensus.HeaderChain.ForkChoice
import BtcLean.Impl.ISA.RV64.Chain.HeaderOutcome

/-!
  # The header chain of btcd is the one that the consensus rules prefer

  A node of the consensus model follows a valid header chain with the most work.
  This module compares the results of maybeAcceptBlockHeader with this rule.

  Checked claims:
  * `HeaderPass.rule`: an accepted header meets the header rule of the consensus
    model on top of its parent.
  * `HeaderRefusal.reason`: without checkpoints, a refused header has an unknown
    or invalid parent, it is known to be invalid, it comes from the future, or it
    breaks the header rule.
  * `NodeOutcome.choice`: if all known chains are valid and the header chain is
    preferred among them, then this still holds behind the function.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Consensus BtcLean.Consensus.Pow
open Go

/-- The chains of all known blocks. -/
def knownChains (T : Hash256 → List BlockHeader) : Set (List BlockHeader) :=
  {l | ∃ K, T K ≠ [] ∧ T K = l}

/-- All known chains are valid, and the one that ends with the block `H` is
preferred. The database already has each full block. -/
structure HeaderChoice (P : HeaderChainParams) (T : Hash256 → List BlockHeader)
    (status : Hash256 → BitVec 64) (pending : Hash256 → Prop) (H : Hash256) : Prop where
  /-- Each known chain is valid. -/
  valid : ∀ K, T K ≠ [] → ValidHeaderChain P (T K)
  /-- No known chain has more work than the header chain. -/
  preferred : P.PreferredHeaderChain (knownChains T) (T H)
  /-- The database already has each full block. -/
  light : ∀ K, T K ≠ [] → pending K → status K &&& 1#64 = 0#64

variable {G : Program} {P : HeaderChainParams} {m heap : Memory} {fast check skip : Bool}
  {times : Nat → Prop} {good : Nat → Hash256 → Bool} {last : Option Nat → Prop}
  {T T' : Hash256 → List BlockHeader} {status status' : Hash256 → BitVec 64}
  {pending pending' : Hash256 → Prop} {H H' : Hash256} {h : BlockHeader} {q : Nat → Word} {c : Nat}

private theorem rule_iff (tree : HeaderTree P T) (known : T h.prevBlockHash ≠ [])
    (limit : P.pow.powLimit < 2 ^ 256) :
    P.headerRule.Holds (T h.prevBlockHash, h) ↔
      powVerdict P.pow.powLimit h true = none ∧
        ruleCode P false (.onTop (T h.prevBlockHash) h) = none := by
  obtain ⟨x, l, eq⟩ := List.exists_cons_of_ne_nil known
  have link : HeaderChainParams.linkRule.Holds (T h.prevBlockHash, h) :=
    (HeaderChainParams.linkRule_holds_iff _ _).mpr ⟨x, l, eq, (tree.hash _ x l eq).symm⟩
  rw [powVerdict_eq_none_iff limit, P.pow.checkProofOfWork_iff, ruleCode_eq_none_iff_rules]
  simp only [HeaderChainParams.headerRule, Rule.all, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq]
  exact ⟨fun rule => rule.2, fun rule => ⟨link, rule⟩⟩

private theorem pow_fine (pass : HeaderPass P fast true skip times good last T status h) :
    powVerdict P.pow.powLimit h true = none := by
  have verdict := pass.sanity
  generalize eq : (none : Option Nat) = e at verdict
  cases verdict with
  | pow c bad => cases eq
  | time now fine shown => exact fine.trans eq

/-- An accepted header meets the header rule on top of its parent. -/
theorem HeaderPass.rule (pass : HeaderPass P false true skip times good last T status h)
    (tree : HeaderTree P T) (limit : P.pow.powLimit < 2 ^ 256) :
    P.headerRule.Holds (T h.prevBlockHash, h) :=
  (rule_iff tree pass.known limit).mpr ⟨pow_fine pass, pass.code⟩

/-- Without checkpoints, the function only refuses a header for one of these
reasons. -/
theorem HeaderRefusal.reason
    (bad : HeaderRefusal P false true skip times (fun _ _ => true) (· = none) T status h c)
    (tree : HeaderTree P T) (limit : P.pow.powLimit < 2 ^ 256) :
    T h.prevBlockHash = [] ∨ status h.prevBlockHash &&& 12#64 ≠ 0#64 ∨
      T h.hash ≠ [] ∧ (status h.hash &&& 4#64 ≠ 0#64 ∨ status h.hash &&& 8#64 ≠ 0#64) ∨
      (∃ now, times now ∧ ¬futureTimeRule.Holds (now, h)) ∨
      ¬P.headerRule.Holds (T h.prevBlockHash, h) := by
  by_cases known : T h.prevBlockHash = []
  · exact .inl known
  have broken (no : powVerdict P.pow.powLimit h true ≠ none ∨
      ruleCode P false (.onTop (T h.prevBlockHash) h) ≠ none) :
      ¬P.headerRule.Holds (T h.prevBlockHash, h) := fun rule =>
    no.elim (fun no => no ((rule_iff tree known limit).mp rule).1)
      fun no => no ((rule_iff tree known limit).mp rule).2
  cases bad with
  | orphan none => exact .inl none
  | parent some bad => exact .inr (.inl bad)
  | broken some bad => exact .inr (.inr (.inl ⟨some, .inl bad⟩))
  | descends some bad => exact .inr (.inr (.inl ⟨some, .inr bad⟩))
  | sanity c bad =>
    generalize eq : some c = e at bad
    cases bad with
    | pow c' bad => exact .inr (.inr (.inr (.inr (broken (.inl (by rw [bad]; simp))))))
    | time now fine shown =>
      refine .inr (.inr (.inr (.inl ⟨now, shown, fun soon => ?_⟩)))
      rw [ite_eq_right (by simpa [futureTimeRule_holds_iff] using soon)] at eq
      cases eq
  | context c bad =>
    refine .inr (.inr (.inr (.inr (broken (.inr fun fine => ?_)))))
    generalize eq : some c = e at bad
    cases bad with
    | rule c' bad => rw [fine] at bad; cases bad
    | skip _ _ => cases eq
    | mismatch _ _ bad => cases bad
    | fork c' _ _ _ reached =>
      subst reached
      simp at eq

private theorem grown_self (same : T h.hash ≠ [] → T h.hash = h :: T h.prevBlockHash) :
    treeWith T h h.hash = h :: T h.prevBlockHash := by
  unfold treeWith
  split_ifs with new
  · exact growTree_self
  · exact same new

private theorem grown_of_ne {K : Hash256} (ne : K ≠ h.hash) : treeWith T h K = T K := by
  unfold treeWith
  split_ifs
  · exact growTree_of_ne ne
  · rfl

/-- The header chain is still the preferred one behind the function. If the block
is known, its node must have the same header. This only fails if two headers have
the same hash. -/
theorem NodeOutcome.choice
    (outcome : NodeOutcome G P m false true skip times good last T status pending H h q heap T'
      status' pending' H')
    (before : HeaderChoice P T status pending H) (tree : HeaderTree P T)
    (limit : P.pow.powLimit < 2 ^ 256)
    (same : T h.hash ≠ [] → T h.hash = h :: T h.prevBlockHash) :
    HeaderChoice P T' status' pending' H' := by
  obtain ⟨valid, preferred, light⟩ := before
  have known : T H ≠ [] := preferred.2.1.ne_nil
  have grown (pass : HeaderPass P false true skip times good last T status h) :
      ValidHeaderChain P (h :: T h.prevBlockHash) ∧
        ∀ K, treeWith T h K ≠ [] → ValidHeaderChain P (treeWith T h K) := by
    obtain ⟨x, l, eq⟩ := List.exists_cons_of_ne_nil pass.known
    have new : ValidHeaderChain P (h :: T h.prevBlockHash) := by
      have rule := pass.rule tree limit
      have old := valid _ pass.known
      rw [eq] at rule old ⊢
      exact ⟨rule, old⟩
    refine ⟨new, fun K some => ?_⟩
    by_cases at_ : K = h.hash
    · rw [at_, grown_self same]
      exact new
    · rw [grown_of_ne at_] at some ⊢
      exact valid K some
  cases outcome with
  | refused c bad error => exact ⟨valid, preferred, light⟩
  | known some clean on yes => exact ⟨valid, preferred, light⟩
  | storedBest some clean off follows yes =>
    have less : chainWork (T H) < chainWork (T h.hash) := by
      rcases follows with rfl | more
      · have new := valid _ some
        rw [same some] at new ⊢
        obtain ⟨x, l, eq⟩ := List.exists_cons_of_ne_nil known
        rw [eq] at new ⊢
        exact new.chainWork_lt_cons
      · exact more
    exact absurd (preferred.2.2 _ ⟨_, some, rfl⟩ (valid _ some)) (not_le.mpr less)
  | storedSide some clean off stays no => exact ⟨valid, preferred, light⟩
  | best pass follows yes =>
    obtain ⟨new, valid'⟩ := grown pass
    have more : chainWork (T H) < chainWork (treeWith T h h.hash) := by
      rcases follows with rfl | more
      · rw [grown_self same]
        obtain ⟨x, l, eq⟩ := List.exists_cons_of_ne_nil known
        rw [eq] at new ⊢
        exact new.chainWork_lt_cons
      · rwa [grown_old known] at more
    refine ⟨valid', ⟨⟨_, grown_some, rfl⟩, valid' _ grown_some, ?_⟩, fun _ _ no => no.elim⟩
    rintro _ ⟨K, some, rfl⟩ -
    by_cases at_ : K = h.hash
    · rw [at_]
    · rw [grown_of_ne at_] at some ⊢
      exact (preferred.2.2 _ ⟨K, some, rfl⟩ (valid K some)).trans more.le
  | side pass stays no =>
    obtain ⟨new, valid'⟩ := grown pass
    have some' : treeWith T h H ≠ [] := by rwa [grown_old known]
    refine ⟨valid', ⟨⟨_, some', rfl⟩, valid' _ some', ?_⟩, fun _ _ no => no.elim⟩
    rintro _ ⟨K, some, rfl⟩ -
    by_cases at_ : K = h.hash
    · rw [at_]
      exact not_lt.mp fun more => stays (.inr more)
    · rw [grown_of_ne at_] at some ⊢
      rw [grown_old known]
      exact preferred.2.2 _ ⟨K, some, rfl⟩ (valid K some)
  | failed pass full no =>
    obtain ⟨K, some, wait, bit⟩ := full
    exact absurd (light K some wait) bit

end BtcLean.Impl.ISA.RV64.Chain
