import BtcLean.Impl.ISA.RV64.Chain.HeaderPass
import BtcLean.Impl.ISA.RV64.Chain.HeaderTree

/-!
  # The tree of headers behind maybeAcceptBlockHeader

  The function adds a header to the tree if the block is not known yet.

  Checked claims:
  * `HeaderPass.bits`: an accepted header has a valid target.
  * `HeaderPass.code`: it breaks no rule about the headers before it.
  * `HeaderPass.fixed`: on a network whose difficulty never changes, it has the
    same target as all others.
  * `HeaderTree.grown`: the tree with an accepted header is a tree.
  * `grown_some`: the block of the header is known afterwards.
  * `grown_length`: the tree is higher by at most one block.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Consensus

/-- The tree of the known blocks behind the function. -/
def treeWith (T : Hash256 → List BlockHeader) (h : BlockHeader) : Hash256 → List BlockHeader :=
  if T h.hash = [] then growTree T h else T

/-- The status of the known blocks behind the function. A new block has the
status 16, which says that its header is known. -/
def statusWith (T : Hash256 → List BlockHeader) (status : Hash256 → BitVec 64) (h : BlockHeader) :
    Hash256 → BitVec 64 :=
  if T h.hash = [] then Function.update status h.hash 16#64 else status

variable {P : HeaderChainParams} {fast check skip : Bool} {times : Nat → Prop}
  {good : Nat → Hash256 → Bool} {last : Option Nat → Prop} {T : Hash256 → List BlockHeader}
  {status : Hash256 → BitVec 64} {h x : BlockHeader} {l : List BlockHeader} {n height : Nat}
  {time b : UInt32} {H : Hash256} {p : PowParams}

/-- An accepted header has a valid target. -/
theorem HeaderPass.bits (pass : HeaderPass P fast check skip times good last T status h)
    (limit : P.pow.powLimit < 2 ^ 256) : (P.pow.deriveTarget h.bits).isSome := by
  have verdict := pass.sanity
  generalize eq : (none : Option Nat) = e at verdict
  cases verdict with
  | pow c bad => cases eq
  | time now fine shown =>
    rw [Option.isSome_iff_exists, ← powVerdict_range limit]
    unfold powVerdict at fine ⊢
    split_ifs at fine with range high
    rw [ite_eq_right range, ite_eq_right (fun h => absurd h.1 (by decide))]

private theorem walk_fixed (same : ∀ y ∈ x :: l, y.bits = p.powLimitCompact)
    (eq : p.minDifficultyWalk height x l = some b) : b = p.powLimitCompact := by
  induction l generalizing height x with
  | nil =>
    unfold PowParams.minDifficultyWalk at eq
    split_ifs at eq
    cases eq
    exact same x (.head _)
  | cons y l ih =>
    unfold PowParams.minDifficultyWalk at eq
    split_ifs at eq
    · exact ih (fun z mem => same z (.tail _ mem)) eq
    · cases eq
      exact same x (.head _)

private theorem next_fixed (none : p.noRetargeting = true)
    (same : ∀ y ∈ l, y.bits = p.powLimitCompact)
    (eq : p.getNextWorkRequired height l time = some b) : b = p.powLimitCompact := by
  unfold PowParams.getNextWorkRequired at eq
  split at eq
  · cases eq
  · split_ifs at eq
    · exact (Option.some.inj eq).symm
    · exact walk_fixed same eq
    · cases eq
      exact same _ (.head _)
    · obtain ⟨y, _, rfl⟩ := Option.map_eq_some_iff.mp eq
      rw [PowParams.calculateNextWorkRequired, ite_eq_left none]
      exact same _ (.head _)

/-- An accepted header breaks no rule about the headers before it. -/
theorem HeaderPass.code (pass : HeaderPass P fast check skip times good last T status h) :
    ruleCode P fast (.onTop (T h.prevBlockHash) h) = none := by
  have verdict := pass.context
  generalize eq : (none : Option Nat) = e at verdict
  cases verdict with
  | rule c bad => cases eq
  | skip fine no => exact fine
  | mismatch fine yes bad => cases eq
  | fork c fine yes same reached => exact fine.trans eq

/-- On a network whose difficulty never changes, an accepted header has the same
target as all others. -/
theorem HeaderPass.fixed (pass : HeaderPass P fast check skip times good last T status h)
    (slow : fast = false) (none : P.pow.noRetargeting = true)
    (same : ∀ x ∈ T h.prevBlockHash, x.bits = P.pow.powLimitCompact) :
    h.bits = P.pow.powLimitCompact := by
  have rule := ((ruleCode_eq_none_iff.mp pass.code).1 slow).1
  rw [P.bitsRule_requiredBits_holds_iff] at rule
  exact next_fixed none same rule

/-- The tree with an accepted header is a tree. -/
theorem HeaderTree.grown (tree : HeaderTree P T)
    (pass : HeaderPass P fast check skip times good last T status h)
    (limit : P.pow.powLimit < 2 ^ 256) (slow : P.pow.noRetargeting = true → fast = false) :
    HeaderTree P (treeWith T h) := by
  unfold treeWith
  split_ifs with new
  · exact tree.push new pass.known (pass.bits limit) fun none =>
      pass.fixed (slow none) none (tree.fixed none _)
  · exact tree

/-- The block of the header is known afterwards. -/
theorem grown_some : treeWith T h h.hash ≠ [] := by
  unfold treeWith
  split_ifs with new
  · rw [growTree_self]
    exact List.cons_ne_nil _ _
  · exact new

/-- The known chains stay the same. -/
theorem grown_old (old : T H ≠ []) : treeWith T h H = T H := by
  unfold treeWith
  split_ifs with new
  · exact growTree_old new old
  · rfl

/-- The tree is higher by at most one block. -/
theorem grown_length (few : ∀ H, (T H).length ≤ n) (H : Hash256) :
    (treeWith T h H).length ≤ n + 1 := by
  unfold treeWith growTree
  split_ifs with new
  · by_cases eq : H = h.hash
    · subst eq
      rw [Function.update_self, List.length_cons]
      exact Nat.succ_le_succ (few _)
    · rw [Function.update_of_ne eq]
      exact (few H).trans n.le_succ
  · exact (few H).trans n.le_succ

end BtcLean.Impl.ISA.RV64.Chain
