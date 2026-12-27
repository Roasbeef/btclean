import BtcLean.Impl.ISA.RV64.Chain.RootReject

/-!
  # CheckMerkleRoot in Core on RV64

  Checked claims:
  * `leads_checkMerkleRoot`: the function returns true exactly if the block
    satisfies `Block.MerkleChecked`. It then sets the flag of the block.
    Otherwise it records the rejection `BLOCK_MUTATED` in the state.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean BtcLean.Impl.BitcoinCore
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {b : BtcLean.Block}
  {m mid heap : Memory} {r u : Nat → Word} {cell : Word}

/-- The result of a check with the condition `P`. The ranges `ok` may change if the
check succeeds. If it fails the state at `st` records the code `code`. -/
def Judged (p : Permissions) (H : Heap (Data p)) (P : Prop) (st code : Word)
    (ok : List (Word × Nat)) (S : Word × Nat) (c : Nat) (m : Memory) (q : Nat → Word)
    (heap : Memory) : Prop :=
  (P ∧ q 10 = 1#64 ∧ Since H [] (ok ++ [S]) c m heap) ∨
    (¬P ∧ q 10 = 0#64 ∧ Since H [] [(st, 72), S] c m heap ∧ RejectedState p H st code m heap)

/-- The ranges of the check. -/
abbrev judgedRanges (st : Word) (ok : List (Word × Nat)) (S : Word × Nat) : List (Word × Nat) :=
  (st, 72) :: S :: ok

/-- The bytes that a check keeps. -/
theorem Judged.keeps {P : Prop} {st code : Word} {ok : List (Word × Nat)} {S : Word × Nat} {c : Nat}
    {q : Nat → Word} (h : Judged p H P st code ok S c m q heap) :
    H.Keeps (judgedRanges st ok S) m heap := by
  rcases h with ⟨_, _, step⟩ | ⟨_, _, step, _⟩
  all_goals
    refine (step.parts fun q mem => ⟨q, ?_, .refl⟩).keeps
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at mem ⊢
    tauto

set_option maxRecDepth 65536 in
/-- `CheckMerkleRoot` decides `Block.MerkleChecked`. -/
theorem leads_checkMerkleRoot (host : Host p lib cell m) (code : Linked p CoreBlockRV64.image m)
    (cover : CheckCover p lib H) (site : RootCheckSite p H b r m)
    (room : ∃ k, H.room m (k + (rootCost b.txs.val.length + 4))) :
    Leads p lib ⟨coreRV64CheckMerkleRootBase, r, m⟩
      (Handed H ⟨coreRV64CheckMerkleRootBase, r, m⟩
        (judgedRanges (r 11) [(r 10 + 106#64, 1)] (r 2 - 4624#64, 4624))
        (Judged p H b.MerkleChecked (r 11) 5#64 [(r 10 + 106#64, 1)] (r 2 - 4624#64, 4624)
          (rootCost b.txs.val.length + 4) m)) := by
  have site' := site
  obtain ⟨link, stack, stackTaken, _, _, flag, flagGap, state, stateGap, texts, _⟩ := site'
  have flagOwn := flag.own
  have finish {u : Nat → Word} {heap : Memory} {v : Word} (saved : RootCheckSaved p lib cell r heap)
      (u2 : u 2 = r 2 - 160#64) (u19 : u 19 = v) (u20 : u 20 = cell)
      (kept : Keeps [3, 4, 21, 22, 23, 24, 25, 26, 27] u r)
      (judged : ∀ q : Nat → Word, q 10 = v → Judged p H b.MerkleChecked (r 11) 5#64
        [(r 10 + 106#64, 1)] (r 2 - 4624#64, 4624) (rootCost b.txs.val.length + 4) m q heap) :
      Leads p lib ⟨coreRV64CheckMerkleRootBase + 40#64, u, heap⟩
        (Handed H ⟨coreRV64CheckMerkleRootBase, r, m⟩
          (judgedRanges (r 11) [(r 10 + 106#64, 1)] (r 2 - 4624#64, 4624))
          (Judged p H b.MerkleChecked (r 11) 5#64 [(r 10 + 106#64, 1)] (r 2 - 4624#64, 4624)
            (rootCost b.txs.val.length + 4) m)) :=
    rootExit stack saved u2 u19 u20 kept fun q q10 q2 all =>
      handed_back link rfl q2 all (judged q q10).keeps (judged q q10)
  by_cases unset : readLE m (r 10 + 106#64) 1 = 0#64
  · refine (rootKnown host code cover site (room.imp fun k all => ?_) unset).bind ?_
    · exact room_fewer (n := 4) (by rwa [Nat.add_assoc])
    rintro ⟨_, u, mid⟩ ⟨pc, known⟩
    dsimp only at pc known
    subst pc
    have reject (c : RootFault) (not : ¬b.MerkleChecked) (w : Nat → Word)
        (regs : RootCheckRegs cell r w) : Leads p lib ⟨c.base, w, mid⟩
        (Handed H ⟨coreRV64CheckMerkleRootBase, r, m⟩
          (judgedRanges (r 11) [(r 10 + 106#64, 1)] (r 2 - 4624#64, 4624))
          (Judged p H b.MerkleChecked (r 11) 5#64 [(r 10 + 106#64, 1)] (r 2 - 4624#64, 4624)
            (rootCost b.txs.val.length + 4) m)) := by
      obtain ⟨saved, _, later, step, _, _⟩ := known
      have gap : ∀ q ∈ [(r 2 - 4624#64, 4624)], Apart q (r 11, 72) := by simpa using stateGap
      refine (rootReject c saved.host saved.code cover (site.desk.since step)
        (state.since step gap) (texts.frozen later) (step.left room) regs).bind ?_
      rintro ⟨_, w, fin⟩ ⟨pc, ⟨⟨u2, _, _, _, u19, u20, kept⟩, host, code, same, last, rejected⟩⟩
      dsimp only at pc
      subst pc
      refine finish (v := 0#64) ?_ u2 u19 u20 kept fun q q10 => .inr ⟨not, q10, ?_, ?_⟩
      · refine saved.copied host code
          (last.copy (taken_part (step.owned stackTaken) (by region)) ?_)
          (fixed_copy same saved.host.guardFixed)
        simpa using ⟨by region, by region, by region, by region⟩
      · refine (step.parts (T := [(r 11, 72), (r 2 - 4624#64, 4624)]) ?_).before last ?_
        · simp [Part.refl]
        · simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
            forall_eq_or_imp, forall_eq]
          exact ⟨.inl .refl, .inr (by region), .inr (by region), .inr (by region)⟩
      · exact rejected.before step
    obtain ⟨saved, regs, later, step, root, mutated⟩ := known
    have regs' := regs
    obtain ⟨u2, u8, u9, u19, u20, kept⟩ := regs'
    have host' := saved.host
    obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes⟩ := host'
    have code' := saved.code .checkMerkleRoot
    rv_run code' 130 250 40
    refine leads_branch (fun same => ?_) fun differs => ?_
    · have same := root.mp same
      rv_run code' 130 250 40
      cases flagged : (computeMerkleRoot (b.txs.val.map Tx.txid)).2
      all_goals rw [flagged] at mutated
      · refine leads_branch (fun _ => ?_) fun no => absurd rfl no
        have write := flag.own.write
        rv_run code' 40
        have store : Changes [(r 10 + 106#64, 1)] mid _ :=
          .store (width := 1) (off := 0) (.head _) (by decide) (BitVec.add_zero _).symm mid 1#64
        have fixed := changes_frozen store (by simpa using write)
        have last : Since H [] [(r 10 + 106#64, 1)] 0 mid _ :=
          .changes store (by simpa using step.owned flag.taken)
        have saved := saved.copied (saved.host.frozen fixed) (saved.code.frozen fixed)
          (changes_copy store (by simpa using by region)) (fixed_copy fixed guardFixed)
        have all : Since H [] ([(r 10 + 106#64, 1)] ++ [(r 2 - 4624#64, 4624)])
            (rootCost b.txs.val.length + 0) m _ :=
          (step.parts (by simp [Part.refl])).before last (by simp [Part.refl])
        refine finish (v := 1#64) saved ?_ ?_ ?_ ?_ fun q q10 =>
          .inl ⟨⟨same, flagged⟩, q10, all.less (by omega)⟩
        all_goals rv_fact
      · refine leads_branch (fun no => absurd no (by decide)) fun _ => ?_
        refine reject .mutated (fun ok => ?_) _ ?_
        · exact absurd (flagged.symm.trans ok.2) (by decide)
        · constructor <;> rv_fact
    · exact reject .differs (fun ok => differs (root.mpr ok.1)) _ regs
  · have code' := code .checkMerkleRoot
    have host' := host
    obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes⟩ := host'
    rv_run code' 40
    refine leads_branch (fun yes => absurd yes unset) fun _ => ?_
    rv_run code' 40
    refine leads_pause (known := fun mid => RootCheckSaved p lib cell r mid ∧
      Changes [(r 2 - 4624#64, 4624)] m mid) ⟨?_, by region⟩ ?_
    · constructor <;> rv_fact
    rintro mid ⟨saved, old⟩
    have step : Since H [] [(r 2 - 4624#64, 4624)] 0 m mid :=
      .changes old (by simpa using stackTaken)
    refine finish (v := 1#64) saved ?_ ?_ ?_ ?_ fun q q10 =>
      .inl ⟨flag.value unset, q10, (step.parts (by simp [Part.refl])).less (by omega)⟩
    all_goals rv_fact

end BtcLean.Impl.ISA.RV64.Chain
