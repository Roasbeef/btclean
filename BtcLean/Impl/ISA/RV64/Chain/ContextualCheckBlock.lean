import BtcLean.Consensus.BlockFinality
import BtcLean.Impl.ISA.RV64.Chain.ContextBlock.Enter
import BtcLean.Impl.ISA.RV64.Chain.ContextBlock.Finality
import BtcLean.Impl.ISA.RV64.Chain.ContextBlock.Gate
import BtcLean.Impl.ISA.RV64.Chain.ContextBlock.Heavy
import BtcLean.Impl.ISA.RV64.Chain.ContextBlock.HeightRule
import BtcLean.Impl.ISA.RV64.Chain.ContextBlock.Median
import BtcLean.Impl.ISA.RV64.Chain.ContextBlock.Refuse
import BtcLean.Impl.ISA.RV64.Chain.ContextBlock.Weight
import BtcLean.Impl.ISA.RV64.Chain.ContextBlock.Witness
import BtcLean.Impl.ISA.RV64.Chain.LockValues

/-!
  # ContextualCheckBlock of Core on RV64

  `ContextualCheckBlock` tests the rules for a block that depend on its height, on the median
  time of the previous blocks and on the parameters of the chain, and the limit for its weight.

  Checked claims:
  * `leads_contextualCheckBlock`: the machine code accepts a block exactly when
    `ContextBlock.Accepted` holds: `blockFinalityRule`, `coinbaseHeightRule`,
    `Block.WitnessMalleationChecked` and `Block.WeightWithinLimit`. If one of them fails, then
    the state has the result code of the first rule that fails.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

namespace ContextBlock

/-- The functions of the library that the function calls. -/
structure Cover (p : Permissions) (lib : Library) (H : Heap (Data p)) (M : StreamModel p) :
    Prop extends CheckWitness.Cover p lib H where
  /-- `memmove`. -/
  moves : lib.Covers (moveLibrary p)
  /-- The string streams. -/
  streams : lib.Covers (streamLibrary H M)

/-- The number of requests. -/
def contextCost (b : BtcLean.Block) : Nat := 6 + CheckWitness.checkCost b + 11

/-- The four rules of the function for a block on top of the branch `rest`. -/
def Accepted (P : ChainParams) (rest : Branch) (b : BtcLean.Block) : Prop :=
  (blockFinalityRule P).Holds (rest.length, rest.headers, b) ∧
    (coinbaseHeightRule P).Holds (rest.length, b) ∧
    b.WitnessMalleationChecked P.scriptFlags.segwitHeight rest.length ∧ b.WeightWithinLimit

/-- The result code of the first rule that fails. The code is `BLOCK_MUTATED` for the witness
commitment and `BLOCK_CONSENSUS` for the other rules. -/
def Fails (P : ChainParams) (rest : Branch) (b : BtcLean.Block) (code : Word) : Prop :=
  let early := (blockFinalityRule P).Holds (rest.length, rest.headers, b) ∧
    (coinbaseHeightRule P).Holds (rest.length, b)
  let checked := b.WitnessMalleationChecked P.scriptFlags.segwitHeight rest.length
  (¬early ∧ code = 1#64) ∨ (early ∧ ¬checked ∧ code = 5#64) ∨
    (early ∧ checked ∧ ¬b.WeightWithinLimit ∧ code = 1#64)

/-- The effect of the function. -/
def Checked (p : Permissions) (H : Heap (Data p)) (P : ChainParams) (rest : Branch)
    (b : BtcLean.Block) (r : Nat → Word) (m : Memory) (q : Nat → Word) (heap : Memory) : Prop :=
  Since H [] (touched r) (contextCost b) m heap ∧
    Flag p H (r 10 + 105#64) (CheckWitness.Committed b) heap ∧
    ((Accepted P rest b ∧ q 10 = 1#64 ∧ FreshState p H (r 11) heap) ∨
      (¬Accepted P rest b ∧ q 10 = 0#64 ∧
        ∃ code, Fails P rest b code ∧ RejectedState p H (r 11) code m heap))

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {M : StreamModel p}
  {m heap : Memory} {r u : Nat → Word} {cell a : Word} {b : BtcLean.Block} {P : ChainParams}
  {rest : Branch}

/-- A rule that fails is not satisfied. -/
theorem Fails.not_accepted {code : Word} (h : Fails P rest b code) : ¬Accepted P rest b := by
  rintro ⟨one, two, three, four⟩
  rcases h with ⟨no, _⟩ | ⟨_, no, _⟩ | ⟨_, _, no, _⟩
  · exact no ⟨one, two⟩
  · exact no three
  · exact no four

/-- The loop over the transactions decides the rule for the lock times. -/
theorem finality_iff : (blockFinalityRule P).Holds (rest.length, rest.headers, b) ↔
    ∀ x ∈ b.txs.val, Final x.body rest.length
      (lockTimeCutoff P rest.length rest.headers b.header) := by
  rw [lockTimeCutoff_eq_timeFor]
  change (∀ tx ∈ b.txs.val, _) ↔ _
  exact forall₂_congr fun tx _ => final_iff.symm

/-- The end of the function. -/
theorem ended {v : Word} (site : Site p H P a rest b r m)
    (saved : Saved p lib cell r heap) (u2 : u 2 = r 2 - 800#64) (u21 : u 21 = cell)
    (kept : Keeps untouched u r) (u20 : u 20 = v)
    (checked : ∀ q : Nat → Word, q 10 = v → Checked p H P rest b r m q heap) :
    Leads p lib ⟨coreRV64ContextualCheckBlockBase + 330#64, u, heap⟩
      (Handed H ⟨coreRV64ContextualCheckBlockBase, r, m⟩ (touched r)
        (Checked p H P rest b r m)) :=
  exit site.stack saved u2 u21 kept u20 fun q q10 q2 all =>
    handed_back site.link rfl q2 all (checked q q10).1.keeps (checked q q10)

end ContextBlock

open ContextBlock in
/-- `ContextualCheckBlock` decides the four rules. -/
theorem leads_contextualCheckBlock (host : Host p lib cell m)
    (code : Linked p CoreBlockRV64.image m) (headers : Linked p CoreHeaderRV64.image m)
    (hasher : Linked p hasherImage m) (cover : ContextBlock.Cover p lib H M)
    (site : ContextBlock.Site p H P a rest b r m)
    (room : ∃ k, H.room m (k + ContextBlock.contextCost b)) :
    Leads p lib ⟨coreRV64ContextualCheckBlockBase, r, m⟩
      (Handed H ⟨coreRV64ContextualCheckBlockBase, r, m⟩ (ContextBlock.touched r)
        (ContextBlock.Checked p H P rest b r m)) := by
  have fewer {k : Nat} (few : k ≤ contextCost b) : ∃ j, H.room m (j + k) :=
    room.imp fun j all => room_fewer (n := contextCost b - k) (by
      rwa [Nat.add_assoc, Nat.add_sub_cancel' few])
  have inner {c : Nat} {heap : Memory} (step : Since H [] (ranges r) c m heap)
      (few : c ≤ contextCost b) : Since H [] (touched r) (contextCost b) m heap :=
    (step.parts fun q mem => ⟨q, .tail _ mem, .refl⟩).less few
  -- The rejections before the witness check.
  have reject {c : Nat} {u : Nat → Word} {heap : Memory} (few : c ≤ contextCost b)
      (wrong : ¬((blockFinalityRule P).Holds (rest.length, rest.headers, b) ∧
        (coinbaseHeightRule P).Holds (rest.length, b)))
      (halt : Halted p lib H cell c 0#64 r m u heap)
      (rejected : RejectedState p H (r 11) 1#64 m heap) :
      Leads p lib ⟨coreRV64ContextualCheckBlockBase + 330#64, u, heap⟩
        (Handed H ⟨coreRV64ContextualCheckBlockBase, r, m⟩ (touched r)
          (Checked p H P rest b r m)) :=
    have fails : Fails P rest b 1#64 := .inl ⟨wrong, rfl⟩
    ended site halt.saved halt.u2 halt.u21 halt.kept halt.u20 fun q q10 =>
      ⟨inner halt.step few, site.valid halt.step,
        .inr ⟨fails.not_accepted, q10, _, fails, rejected⟩⟩
  -- The witness check and the weight.
  have rear {n : Word} {c : Nat} {u : Nat → Word} {heap : Memory} (few : c ≤ 6)
      (early : (blockFinalityRule P).Holds (rest.length, rest.headers, b) ∧
        (coinbaseHeightRule P).Holds (rest.length, b))
      (stage : Stage p lib H cell n c r m u heap) (u14 : u 14 = BitVec.ofNat 64 rest.length)
      (u15 : u 15 = a) :
      Leads p lib ⟨coreRV64ContextualCheckBlockBase + 714#64, u, heap⟩
        (Handed H ⟨coreRV64ContextualCheckBlockBase, r, m⟩ (touched r)
          (Checked p H P rest b r m)) := by
    have less : c + CheckWitness.checkCost b + 11 ≤ contextCost b := by
      unfold contextCost
      omega
    refine witness site cover.toCover hasher (fewer (by omega)) stage u14 u15
      (fun no u mid halt flag step rejected => ?_) fun yes u mid now u18 site' step => ?_
    · have fails : Fails P rest b 5#64 := .inr (.inl ⟨early, no, rfl⟩)
      exact ended site halt.saved halt.u2 halt.u21 halt.kept halt.u20 fun q q10 =>
        ⟨step.less (by omega), flag, .inr ⟨fails.not_accepted, q10, _, fails, rejected⟩⟩
    have last {d v : _} {u : Nat → Word} {fin : Memory} (few : d ≤ 11)
        (halt : Halted p lib H cell d v r mid u fin) :
        Since H [] (touched r) (contextCost b) m fin :=
      (step.trans halt.step (by simp) fun q mem => .inl ⟨q, .tail _ mem, .refl⟩).less (by omega)
    refine weighed site' now u18 (fun fits u fin now => ?_) fun large u fin now => ?_
    · have halt : Halted p lib H cell 0 1#64 r mid u fin :=
        ⟨now.saved, now.u2, now.u21, now.u20, now.kept, now.later, now.step⟩
      exact ended site halt.saved halt.u2 halt.u21 halt.kept halt.u20 fun q q10 =>
        ⟨last (by omega) halt, site'.valid halt.step,
          .inl ⟨⟨early.1, early.2, yes, fits⟩, q10, now.fresh⟩⟩
    · have fails : Fails P rest b 1#64 := .inr (.inr ⟨early, yes, large, rfl⟩)
      refine now.heavy site' cover.toRejectCover cover.streams
        (by simpa only [Nat.zero_add] using step.left (fewer less)) fun u fin halt rejected => ?_
      exact ended site halt.saved halt.u2 halt.u21 halt.kept halt.u20 fun q q10 =>
        ⟨last (by omega) halt, site'.valid halt.step,
          .inr ⟨fails.not_accepted, q10, _, fails, rejected.before step⟩⟩
  have ten : 10 ≤ contextCost b := by
    unfold contextCost CheckWitness.checkCost
    omega
  -- The loop over the transactions with the cutoff for the lock times.
  have front {s : Word} {u : Nat → Word} {heap : Memory}
      (stage : Stage p lib H cell (.ofNat 64 rest.length) 0 r m u heap)
      (waiting : Waiting p (lockTimeCutoff P rest.length rest.headers b.header) s b.txs.val u
        heap) :
      Leads p lib ⟨coreRV64ContextualCheckBlockBase + 216#64, u, heap⟩
        (Handed H ⟨coreRV64ContextualCheckBlockBase, r, m⟩ (touched r)
          (Checked p H P rest b r m)) := by
    obtain ⟨x, xs, cons⟩ := List.exists_cons_of_ne_nil site.some
    rw [cons] at waiting
    have early : lockTimeCutoff P rest.length rest.headers b.header < 2 ^ 32 := by
      unfold lockTimeCutoff
      split
      · exact median_lt _
      · exact b.header.time.toNat_lt
    refine finality site.stack site.stackTaken site.stateGap site.low early stage waiting
      (fun final u heap stage => ?_) fun late u heap stage => ?_
    · have final := finality_iff.mpr (cons ▸ final)
      refine gate site stage (fun due u stage => ?_) fun soon u stage u14 u15 => ?_
      · refine startsWith site cover.toRejectCover cover.moves (fewer (by omega)) stage
          (fun no u heap halt rejected => ?_) fun yes u heap stage u14 u15 => ?_
        · exact reject (by omega) (fun all => no (all.2 due)) halt rejected
        · exact rear (by omega) ⟨final, fun _ => yes⟩ stage u14 u15
      · exact rear (by omega) ⟨final, fun due => absurd due soon⟩ stage u14 u15
    · refine stage.refuse site cover.toRejectCover .nonfinal nofun (fewer (by omega))
        fun u heap halt rejected => ?_
      exact reject (by omega) (fun all => late (cons ▸ finality_iff.mp all.1)) halt rejected
  refine enter site host code (fun early u heap s stage waiting => ?_)
    fun late u heap stage some u15 u13 u23 u24 => ?_
  · refine front (s := s) stage ?_
    rwa [lockTimeCutoff, ite_eq_right (by omega)]
  · refine median site cover.moves headers stage some u15 u13 u23 u24
      fun u heap s stage waiting => front (s := s) stage ?_
    rwa [lockTimeCutoff, ite_eq_left late]

end BtcLean.Impl.ISA.RV64.Chain
