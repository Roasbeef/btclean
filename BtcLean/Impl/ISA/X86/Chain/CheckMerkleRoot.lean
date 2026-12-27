import BtcLean.Impl.ISA.X86.Chain.RootComputed
import BtcLean.Impl.ISA.X86.Chain.RootReject
import BtcLean.Impl.ISA.X86.Chain.Ruled

/-!
  # CheckMerkleRoot in Core on x86-64

  Checked claims:
  * `leads_checkMerkleRoot`: the function returns true exactly if the block
    satisfies `Block.MerkleChecked`. It then sets the flag of the block.
    Otherwise it records the rejection `BLOCK_MUTATED` in the state.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean BtcLean.Impl.BitcoinCore
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.RV64.Chain (RejectedState Since changes_copy changes_frozen rootCost
  room_fewer taken_part)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {b : BtcLean.Block} {fs : Word}
  {r u : Nat → Word} {m heap : Memory} {f g : Flags}

/-- The result of the function. The flag of the block is the byte 106. -/
abbrev RootChecked (p : Permissions) (H : Heap (UserData p)) (b : BtcLean.Block) (r : Nat → Word)
    (f : Flags) (m : Memory) (fs : Word) : State → Prop :=
  Handed H ⟨coreAMD64CheckMerkleRootBase, r, f, m, fs⟩
    (ruledRanges (r 6) [(r 7 + 106#64, 1)] (r 4 - 4616#64, 4616))
    (Ruled p H b.MerkleChecked (r 6) 5#64 [(r 7 + 106#64, 1)] (r 4 - 4616#64, 4616)
      (rootCost b.txs.val.length + 4) m)

/-- The end of a rejection. -/
theorem rootRefused (host : Host p lib fs) (site : RootCheckSite p H b r m)
    (stage : RootStage p H fs b.txs.val r m u heap) (not : ¬b.MerkleChecked) {w : Nat → Word}
    {out : Memory} (over : RootRejected p H r heap w out) :
    Leads p lib ⟨coreAMD64CheckMerkleRootBase + 45#64, w, g, out, fs⟩
      (RootChecked p H b r f m fs) := by
  obtain ⟨saved, _, _, _, step, _⟩ := stage
  obtain ⟨w4, w12, kept, df, code, same, last, rejected, _⟩ := over
  have stack := site.stack
  have gap := site.stateGap
  replace saved := saved.copied host same (last.copy
    (step.owned (taken_part site.stackTaken (by region)))
    (by simpa using ⟨by region, by region, by region, by region⟩))
  refine rootLeave host site saved w4 kept df fun q g q0 q4 all df => ?_
  have judged : Ruled p H b.MerkleChecked (r 6) 5#64 [(r 7 + 106#64, 1)] (r 4 - 4616#64, 4616)
      (rootCost b.txs.val.length + 4) m q out := by
    refine .inr ⟨not, by rw [q0, w12]; rfl, ?_, rejected.before step⟩
    refine (step.parts (T := [(r 6, 72), (r 4 - 4616#64, 4616)]) ?_).before last ?_
    · simp [Part.refl]
    · simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
        forall_eq_or_imp, forall_eq]
      exact ⟨.inl .refl, .inr (by region), .inr (by region), .inr (by region)⟩
  exact handed_back rfl q4 all df judged.keeps judged

set_option maxRecDepth 65536 in
/-- `CheckMerkleRoot` decides `Block.MerkleChecked`. -/
theorem leads_checkMerkleRoot (host : Host p lib fs) (code : Linked p CoreBlockAMD64.image m)
    (cover : RootCheckCover p lib H) (site : RootCheckSite p H b r m)
    (room : ∃ k, H.room m (k + (rootCost b.txs.val.length + 4))) :
    Leads p lib ⟨coreAMD64CheckMerkleRootBase, r, f, m, fs⟩ (RootChecked p H b r f m fs) := by
  have stack := site.stack
  have stackTaken := site.stackTaken
  refine rootEnter host code site (fun u g mid set saved old u4 u12 kept df => ?_)
    fun u g mid _ saved old u4 u12 u7 u6 kept df => ?_
  · refine rootLeave host site saved u4 kept df fun q g q0 q4 all df => ?_
    have step : Since H [] [(r 4 - 4616#64, 4616)] 0 m mid :=
      .changes old (by simpa using taken_part stackTaken (by region))
    have judged : Ruled p H b.MerkleChecked (r 6) 5#64 [(r 7 + 106#64, 1)]
        (r 4 - 4616#64, 4616) (rootCost b.txs.val.length + 4) m q mid :=
      .inl ⟨site.flag.value set, by rw [q0, u12]; rfl,
        (step.parts (by simp [Part.refl])).less (by omega)⟩
    exact handed_back rfl q4 all df judged.keeps judged
  refine from_there (rootAsked host cover site saved old (room.imp fun k all => ?_) u4 u12 u7 u6
    kept df) fun u g mid ⟨stage, header, root⟩ => ?_
  · exact room_fewer (n := 4) (by rwa [Nat.add_assoc])
  have gap : ∀ q ∈ [(r 4 - 4616#64, 4616)], Apart q (r 6, 72) := by
    simpa using site.stateGap.mono (.head (by decide))
  refine rootCompared site stage header root (fun u g same stage => ?_)
    fun u g differs stage => ?_
  · have own : Owned (reads p) (writes p) 1 (r 7 + 106#64, 1) := site.flag.own
    have flagTaken := site.flag.taken
    have flagGap := site.flagGap
    have ⟨guard, guardFixed, keep, _, _⟩ := host
    have ⟨saved, ⟨u4, u5, u12, kept, df⟩, u3, later, step, mutated⟩ := stage
    have code := saved.code
    have code' := code .checkMerkleRoot
    x_run code' 45 336
    cases flagged : (computeMerkleRoot (b.txs.val.map Tx.txid)).2
    all_goals rw [flagged] at mutated
    · refine leads_branch (fun _ => ?_) fun no => absurd rfl no
      x_run code' 45
      have store : ∀ v, Changes [(r 7 + 106#64, 1)] mid (storeLE 1 mid (r 7 + 106#64) v) := by
        intro v
        region
      have last := Since.changes (H := H) (store 1#64) (by simpa using step.owned flagTaken)
      have saved := saved.copied host
        (changes_frozen (p := user p) (store 1#64) (by simpa using own.write))
        (changes_copy (store 1#64) (by simpa using by region))
      refine rootLeave host site saved (by x_fact) (by x_keeps) (by x_fact)
        fun q g q0 q4 all df => ?_
      have judged : Ruled p H b.MerkleChecked (r 6) 5#64 [(r 7 + 106#64, 1)]
          (r 4 - 4616#64, 4616) (rootCost b.txs.val.length + 4) m q _ :=
        .inl ⟨⟨same, flagged⟩, by rw [q0]; rfl,
          ((step.parts (T := [(r 7 + 106#64, 1)] ++ [(r 4 - 4616#64, 4616)])
            (by simp [Part.refl])).before last (by simp [Part.refl])).less (by omega)⟩
      exact handed_back rfl q4 all df judged.keeps judged
    · refine leads_branch (fun no => absurd no (by decide)) fun _ => ?_
      refine from_there (rootMutated host cover code (site.desk.since step)
        (site.state.since step gap) (site.texts.frozen later) (step.left room) ?_)
        fun w g out over => rootRefused host site stage (fun ok => ?_) over
      · constructor
        case kept => x_keeps
        all_goals x_fact
      · exact absurd (flagged.symm.trans ok.2) (by decide)
  · exact from_there (rootDiffers host cover stage.saved.code (site.desk.since stage.step)
      (site.state.since stage.step gap) (site.texts.frozen stage.later) (stage.step.left room)
      stage.regs) fun w g out over => rootRefused host site stage (fun ok => differs ok.1) over

end BtcLean.Impl.ISA.X86.Chain
