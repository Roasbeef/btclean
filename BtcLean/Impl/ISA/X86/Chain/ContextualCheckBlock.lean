import BtcLean.Impl.ISA.RV64.Chain.ContextualCheckBlock
import BtcLean.Impl.ISA.RV64.Chain.LockValues
import BtcLean.Impl.ISA.X86.Chain.ContextBlock.Dropped
import BtcLean.Impl.ISA.X86.Chain.ContextBlock.Enter
import BtcLean.Impl.ISA.X86.Chain.ContextBlock.Finality
import BtcLean.Impl.ISA.X86.Chain.ContextBlock.Gate
import BtcLean.Impl.ISA.X86.Chain.ContextBlock.Heavy
import BtcLean.Impl.ISA.X86.Chain.ContextBlock.HeightRule
import BtcLean.Impl.ISA.X86.Chain.ContextBlock.Median
import BtcLean.Impl.ISA.X86.Chain.ContextBlock.Weight
import BtcLean.Impl.ISA.X86.Chain.ContextBlock.Witness

/-!
  # ContextualCheckBlock of Core on x86-64

  `ContextualCheckBlock` tests the rules for a block that depend on its height, on the median
  time of the previous blocks and on the parameters of the chain, and the limit for its weight.

  Checked claims:
  * `leads_contextualCheckBlock`: the machine code accepts a block exactly when `Accepted`
    holds: `blockFinalityRule`, `coinbaseHeightRule`, `Block.WitnessMalleationChecked` and
    `Block.WeightWithinLimit`. If one of them fails, then the state has the result code of the
    first rule that fails.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Branch Flag FreshState RejectedState Since StreamModel
  median_lt room_fewer taken_part)
open BtcLean.Impl.ISA.RV64.Chain.CheckWitness (Committed)
open BtcLean.Impl.ISA.RV64.Chain.ContextBlock (Accepted Fails finality_iff)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

namespace ContextBlock

/-- The functions that `ContextualCheckBlock` calls and that stay outside the proof. -/
structure ContextCover (p : Permissions) (lib : Library) (H : Heap (UserData p))
    (M : StreamModel (user p)) : Prop extends CheckWitness.WitnessCover p lib H where
  /-- The string streams. -/
  streams : lib.Covers (streamLibrary H M)

/-- The number of requests. -/
def contextCost (b : BtcLean.Block) : Nat := 6 + CheckWitness.checkCost b + 11

/-- The effect of the function. -/
def Checked (p : Permissions) (H : Heap (UserData p)) (P : ChainParams) (rest : Branch)
    (b : BtcLean.Block) (r : Nat → Word) (m : Memory) (q : Nat → Word) (heap : Memory) : Prop :=
  Since H [] (touched r) (contextCost b) m heap ∧
    Flag (user p) H (r 7 + 105#64) (Committed b) heap ∧
    ((Accepted P rest b ∧ q 0 = 1#64 ∧ FreshState (user p) H (r 6) heap) ∨
      (¬Accepted P rest b ∧ q 0 = 0#64 ∧
        ∃ code, Fails P rest b code ∧ RejectedState (user p) H (r 6) code m heap))

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {M : StreamModel (user p)}
  {fs : Word} {m heap : Memory} {r u : Nat → Word} {f g : Flags} {a : Word} {b : BtcLean.Block}
  {P : ChainParams} {rest : Branch}

/-- The witness check does not change the return address of the function. -/
theorem Site.returned {c : Nat} (site : Site p H P a rest b r m)
    (step : Since H [] (touched r) c m heap) : readLE heap (r 4) 8 = readLE m (r 4) 8 := by
  have flagGap := site.flagGap
  have stateGap := site.stateGap
  have copy := step.copy (taken_part site.stackTaken (show Part (r 4, 8) _ by region)) (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨(flagGap.mono (by region)).symm, (stateGap.mono (by region)).symm, by region⟩)
  x_fact

/-- The end of the function. -/
theorem ended {v : Word} (host : Host p lib fs) (site : Site p H P a rest b r m)
    (saved : InsertSaved p fs r m heap) (u4 : u 4 = r 4 - 808#64) (df : Forward u) (u0 : u 0 = v)
    (checked : ∀ q : Nat → Word, q 0 = v → Checked p H P rest b r m q heap) :
    Leads p lib ⟨coreAMD64ContextualCheckBlockBase + 395#64, u, g, heap, fs⟩
      (Handed H ⟨coreAMD64ContextualCheckBlockBase, r, f, m, fs⟩ (touched r)
        (Checked p H P rest b r m)) :=
  leave host site saved u4 u0 df fun q _ q0 q4 all df =>
    handed_back rfl q4 all df (checked q q0).1.keeps (checked q q0)

end ContextBlock

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {M : StreamModel (user p)}
  {fs : Word} {m : Memory} {r : Nat → Word} {f : Flags} {a : Word} {b : BtcLean.Block}
  {P : ChainParams} {rest : Branch}

open ContextBlock in
/-- `ContextualCheckBlock` decides the four rules. -/
theorem leads_contextualCheckBlock (host : Host p lib fs)
    (code : Linked p CoreBlockAMD64.image m) (headers : Linked p CoreHeaderAMD64.image m)
    (hasher : Linked p hasherImage m) (cover : ContextCover p lib H M)
    (site : ContextBlock.Site p H P a rest b r m)
    (room : ∃ k, H.room m (k + ContextBlock.contextCost b)) :
    Leads p lib ⟨coreAMD64ContextualCheckBlockBase, r, f, m, fs⟩
      (Handed H ⟨coreAMD64ContextualCheckBlockBase, r, f, m, fs⟩ (ContextBlock.touched r)
        (ContextBlock.Checked p H P rest b r m)) := by
  have fewer {k : Nat} (few : k ≤ contextCost b) : ∃ j, H.room m (j + k) :=
    room.imp fun j all => room_fewer (n := contextCost b - k) (by
      rwa [Nat.add_assoc, Nat.add_sub_cancel' few])
  have inner {c : Nat} {heap : Memory} (step : Since H [] (ranges r) c m heap)
      (few : c ≤ contextCost b) : Since H [] (touched r) (contextCost b) m heap :=
    (step.parts fun q mem => ⟨q, .tail _ mem, .refl⟩).less few
  -- The rejections before the witness check.
  have reject {c : Nat} {u : Nat → Word} {g : Flags} {heap : Memory} (few : c ≤ contextCost b)
      (wrong : ¬((blockFinalityRule P).Holds (rest.length, rest.headers, b) ∧
        (coinbaseHeightRule P).Holds (rest.length, b)))
      (halt : Halted p H fs c 0#64 r m u heap)
      (rejected : RejectedState (user p) H (r 6) 1#64 m heap) :
      Leads p lib ⟨coreAMD64ContextualCheckBlockBase + 395#64, u, g, heap, fs⟩
        (Handed H ⟨coreAMD64ContextualCheckBlockBase, r, f, m, fs⟩ (touched r)
          (Checked p H P rest b r m)) :=
    have fails : Fails P rest b 1#64 := .inl ⟨wrong, rfl⟩
    ended host site halt.saved halt.u4 halt.df halt.u0 fun q q0 =>
      ⟨inner halt.step few, site.valid halt.step,
        .inr ⟨fails.not_accepted, q0, _, fails, rejected⟩⟩
  -- The witness check and the weight.
  have rear {n : Word} {c : Nat} {u : Nat → Word} {g : Flags} {heap : Memory} (few : c ≤ 6)
      (early : (blockFinalityRule P).Holds (rest.length, rest.headers, b) ∧
        (coinbaseHeightRule P).Holds (rest.length, b))
      (stage : Stage p H fs n c r m u heap) (u2 : u 2 = BitVec.ofNat 64 rest.length)
      (u0 : u 0 = a) :
      Leads p lib ⟨coreAMD64ContextualCheckBlockBase + 634#64, u, g, heap, fs⟩
        (Handed H ⟨coreAMD64ContextualCheckBlockBase, r, f, m, fs⟩ (touched r)
          (Checked p H P rest b r m)) := by
    have less : c + CheckWitness.checkCost b + 11 ≤ contextCost b := by
      unfold contextCost
      omega
    refine witness site host cover.toWitnessCover hasher (fewer (by omega)) stage u2 u0
      (fun no u g mid halt flag step rejected => ?_) fun yes u g mid now u12 one site' step => ?_
    · have fails : Fails P rest b 5#64 := .inr (.inl ⟨early, no, rfl⟩)
      exact ended host site { halt.saved with link := halt.saved.link.trans (site.returned step) }
        halt.u4 halt.df halt.u0 fun q q0 =>
        ⟨step.less (by omega), flag, .inr ⟨fails.not_accepted, q0, _, fails, rejected⟩⟩
    have last {d v : _} {u : Nat → Word} {fin : Memory} (few : d ≤ 11)
        (halt : Halted p H fs d v r mid u fin) :
        Since H [] (touched r) (contextCost b) m fin :=
      (step.trans halt.step (by simp) fun q mem => .inl ⟨q, .tail _ mem, .refl⟩).less (by omega)
    have back {fin : Memory} (saved : InsertSaved p fs r mid fin) : InsertSaved p fs r m fin :=
      { saved with link := saved.link.trans (site.returned step) }
    refine weighed site' host now u12 one (fun fits u g fin now u0 => ?_)
      fun large u g fin now => ?_
    · have halt : Halted p H fs 0 1#64 r mid u fin :=
        ⟨now.saved, now.u4, u0, now.df, now.later, now.step⟩
      exact ended host site (back halt.saved) halt.u4 halt.df halt.u0 fun q q0 =>
        ⟨last (by omega) halt, site'.valid halt.step,
          .inl ⟨⟨early.1, early.2, yes, fits⟩, q0, now.fresh⟩⟩
    · have fails : Fails P rest b 1#64 := .inr (.inr ⟨early, yes, large, rfl⟩)
      refine Closing.heavy host cover.toWitnessCover site' now cover.streams
        (by simpa only [Nat.zero_add] using step.left (fewer less))
        fun u g fin halt rejected => ?_
      exact ended host site (back halt.saved) halt.u4 halt.df halt.u0 fun q q0 =>
        ⟨last (by omega) halt, site'.valid halt.step,
          .inr ⟨fails.not_accepted, q0, _, fails, rejected.before step⟩⟩
  have ten : 10 ≤ contextCost b := by
    unfold contextCost CheckWitness.checkCost
    omega
  -- The loop over the transactions with the cutoff for the lock times.
  have front {s : Word} {u : Nat → Word} {g : Flags} {heap : Memory}
      (stage : Stage p H fs (.ofNat 64 rest.length) 0 r m u heap)
      (waiting : Waiting p (lockTimeCutoff P rest.length rest.headers b.header) s b.txs.val u
        heap) :
      Leads p lib ⟨coreAMD64ContextualCheckBlockBase + 269#64, u, g, heap, fs⟩
        (Handed H ⟨coreAMD64ContextualCheckBlockBase, r, f, m, fs⟩ (touched r)
          (Checked p H P rest b r m)) := by
    obtain ⟨x, xs, cons⟩ := List.exists_cons_of_ne_nil site.some
    rw [cons] at waiting
    have early : lockTimeCutoff P rest.length rest.headers b.header < 2 ^ 32 := by
      unfold lockTimeCutoff
      split
      · exact median_lt _
      · exact b.header.time.toNat_lt
    refine finality host site.stack site.stackTaken site.stateGap site.low early stage waiting
      (fun final u g heap stage => ?_) fun late u g heap stage => ?_
    · have final := finality_iff.mpr (cons ▸ final)
      refine gate site host stage (fun due u g stage => ?_) fun soon u g stage u2 u0 => ?_
      · refine startsWith site host cover.toWitnessCover (fewer (by omega)) stage
          (fun no u g heap halt rejected => ?_) fun yes n u g heap stage u2 u0 => ?_
        · exact reject (by omega) (fun all => no (all.2 due)) halt rejected
        · exact rear (by omega) ⟨final, fun _ => yes⟩ stage u2 u0
      · exact rear (by omega) ⟨final, fun due => absurd due soon⟩ stage u2 u0
    · refine stage.refuse site host cover.toWitnessCover .nonfinal nofun (fewer (by omega))
        fun u g heap halt rejected => ?_
      exact reject (by omega) (fun all => late (cons ▸ finality_iff.mp all.1)) halt rejected
  refine enter site host code (fun early u g heap s stage waiting => ?_)
    fun late u g heap stage some u0 u2 u13 u14 => ?_
  · refine front (s := s) stage ?_
    rwa [lockTimeCutoff, ite_eq_right (by omega)]
  · refine median site host headers stage some u0 u2 u13 u14
      fun u g heap s stage waiting => front (s := s) stage ?_
    rwa [lockTimeCutoff, ite_eq_left late]

end BtcLean.Impl.ISA.X86.Chain
