import BtcLean.Impl.ISA.RV64.Chain.CheckBlock.Frame

/-!
  # The first two checks of CheckBlock in Core on RV64

  The function returns true at once if the block has passed all checks before. Otherwise it
  calls `CheckBlockHeader` and, if the caller wants it, `CheckMerkleRoot`.

  Checked claims:
  * `start`: the first instructions and the check of the header.
  * `rooted`: the check of the merkle root.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.CheckBlock

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {m heap : Memory}
  {r u : Nat → Word} {cell : Word} {params : PowParams} {b : BtcLean.Block} {post : State → Prop}
  {c : Nat}

/-- What holds when the function has its result. -/
structure Halted (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell : Word)
    (c : Nat) (r : Nat → Word) (m : Memory) (u : Nat → Word) (heap : Memory) : Prop where
  /-- The frame. -/
  saved : Saved p lib cell r heap
  /-- The stack pointer. -/
  u2 : u 2 = r 2 - 368#64
  /-- The address of the guard. -/
  u20 : u 20 = cell
  /-- Registers that the function never touches. -/
  kept : Keeps [3, 4] u r
  /-- Read-only bytes are the same. -/
  later : Later p m heap
  /-- Only the state, the stack and new blocks have changed. -/
  step : Since H [] (ranges r) c m heap

set_option maxRecDepth 65536 in
/-- The first instructions and the check of the header. -/
theorem start (site : Site p H params b r m) (host : Host p lib cell m) (code : HeaderCode p m)
    (cover : HeaderCover p lib H) (room : ∃ k, H.room m (k + 4))
    (known : ∀ u heap, Halted p lib H cell 0 r m u heap → FreshState p H (r 11) heap →
      readLE m (r 10 + 104#64) 1 ≠ 0#64 →
      Leads p lib ⟨coreRV64CheckBlockBase + 52#64, u, heap⟩ post)
    (bad : ∀ u heap, Halted p lib H cell 4 r m u heap → u 24 = 0#64 → r 13 ≠ 0#64 →
      ¬Work params b → RejectedState p H (r 11) 4#64 m heap →
      Leads p lib ⟨coreRV64CheckBlockBase + 216#64, u, heap⟩ post)
    (next : ∀ u heap, Stage p lib H cell 4 r m u heap → Wish r u → u 24 = 0#64 →
      (r 13 = 0#64 ∨ Work params b) →
      Leads p lib ⟨coreRV64CheckBlockBase + 78#64, u, heap⟩ post) :
    Leads p lib ⟨coreRV64CheckBlockBase, r, m⟩ post := by
  have stack := site.stack
  have stackTaken := site.stackTaken
  have stateGap := site.stateGap
  have flagGap := site.flagGap
  have flagState := site.flagState
  have ⟨⟨netShown, netFixed⟩, unsigned⟩ := site.unsigned
  have flagOwn := site.passed.own
  have linked := code.text
  have code' := linked .checkBlock
  have host' := host
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes⟩ := host'
  have later : Later p m m := .refl
  rv_run code' 52 66
  refine leads_pause (known := fun fin => Saved p lib cell r fin ∧
    Changes [(r 2 - 16752#64, 16752)] m fin ∧ Later p m fin ∧ HeaderCode p fin)
    ⟨?_, by region, by assumption, by assumption⟩ ?_
  · constructor <;> rv_fact
  clear code' keep linked code host
  rintro fin ⟨saved, stores, later, code⟩
  have inner : Since H [] [(r 2 - 16752#64, 16752)] 0 m fin :=
    .changes stores (by simpa using stackTaken)
  have fresh := site.state.since inner (by simpa using stateGap)
  have code' := saved.code .checkBlock
  have host := saved.host
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, _⟩ := host
  refine leads_branch (fun unset => ?_) fun set => ?_
  · have flag : readLE fin (r 10 + 104#64) 1 = 0#64 := by rv_fact
    have header := site.header.frozen later
    have pow := site.params.frozen later
    have texts := site.headerTexts.frozen later
    have place (q : Nat → Word) (q1 : (q 1).toNat % 2 = 0) (q2 : q 2 = r 2 - 368#64)
        (q10 : q 10 = r 10) (q11 : q 11 = r 11) (q12 : q 12 = r 12) :
        CheckHeader.Site p H params b.header q fin := by
      refine ⟨q1, ?_, ?_, ?_, ?_, ?_, ?_, texts⟩ <;> simp only [q2, q10, q11, q12]
      · region
      · exact inner.owned (taken_part stackTaken (by region))
      · exact header
      · exact pow
      · exact fresh
      · region
    rv_run code'
    rv_heap (leads_checkBlockHeader (cell := cell) host code cover (place _ ?_ ?_ ?_ ?_ ?_)
      (inner.left (c := 0) (by simpa using room))) with q out same keeps ⟨step, judged⟩
    rw [show r 2 + 18446744073709551248#64 - 4720#64 = r 2 - 5088#64 by bv_omega] at step
    have total := (inner.parts (T := ranges r) (by simpa using .inr .refl)).trans step
      (by simp) fun q mem => .inl (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
        rcases mem with rfl | rfl
        · exact ⟨_, .head _, .refl⟩
        · exact ⟨(r 2 - 16752#64, 16752), by simp, by region⟩)
    rw [Nat.zero_add] at total
    have saved := saved.copied host code.text (step.copy (inner.owned (taken_part stackTaken
      (show Part (r 2 - 120#64, 120) _ by region)))
      (by simpa using ⟨(stateGap.mono (by region)).symm, by region⟩)) (fixed_copy same guardFixed)
    split at judged
    · rename_i good
      obtain ⟨q10, fresh⟩ := judged
      have net := fixed_copy later netFixed
      rv_run code'
      rv_run code' 78
      refine next _ out ⟨saved, ?_, later, total, fresh⟩ ?_ ?_ good
      · constructor
        case kept => rv_keeps
        all_goals rv_fact
      · constructor <;> rv_fact
      · rv_fact
    · rename_i wrong
      obtain ⟨q10, rejected⟩ := judged
      rw [not_or] at wrong
      rv_run code' 216
      refine bad _ out ⟨saved, ?_, ?_, ?_, later, total⟩ ?_ wrong.1 wrong.2 (rejected.before inner)
      case refine_3 => rv_keeps
      all_goals rv_fact
  · refine known _ fin ⟨saved, ?_, ?_, ?_, later, inner.parts (by simpa using .inr .refl)⟩
      fresh ?_
    case refine_3 => rv_keeps
    all_goals rv_fact

/-- The ranges that the first two checks change. -/
abbrev early (r : Nat → Word) : List (Word × Nat) := (r 10 + 106#64, 1) :: ranges r

/-- The site is the same after steps of the function that keep the flags valid. -/
theorem Site.after {S : List (Word × Nat)} (site : Site p H params b r m) (later : Later p m heap)
    (step : Since H [] S c m heap) (fresh : FreshState p H (r 11) heap)
    (one : readLE heap (r 10 + 104#64) 1 ≠ 0#64 → Passed params b)
    (two : readLE heap (r 10 + 106#64) 1 ≠ 0#64 → b.MerkleChecked) :
    Site p H params b r heap :=
  { site with
    stackTaken := step.owned site.stackTaken
    header := site.header.frozen later
    txs := site.txs.frozen later
    passed := ⟨site.passed.own, step.owned site.passed.taken, one⟩
    rooted := ⟨site.rooted.own, step.owned site.rooted.taken, two⟩
    params := site.params.frozen later
    unsigned := ⟨site.unsigned.1, by
      have same := fixed_copy later site.unsigned.1.2
      have := site.unsigned.2
      rv_fact⟩
    state := fresh
    headerTexts := site.headerTexts.frozen later
    rootTexts := site.rootTexts.frozen later
    txTexts := site.txTexts.frozen later
    texts := site.texts.frozen later
    inverses := site.inverses.frozen later
    money := site.money.frozen later }

/-- The flags keep their values while the function changes its ranges. -/
theorem Site.flags (site : Site p H params b r m) (step : Since H [] (ranges r) c m heap) :
    readLE heap (r 10 + 104#64) 1 = readLE m (r 10 + 104#64) 1 ∧
      readLE heap (r 10 + 106#64) 1 = readLE m (r 10 + 106#64) 1 := by
  have flagGap := site.flagGap
  have flagState := site.flagState
  have one := step.copy site.passed.taken (by simpa using ⟨by region, by region⟩)
  have two := step.copy site.rooted.taken (by simpa using ⟨by region, by region⟩)
  exact ⟨by rv_fact, by rv_fact⟩

set_option maxRecDepth 65536 in
/-- The check of the merkle root, if the caller wants it. The next checks start with the memory
that it leaves. -/
theorem rooted (site : Site p H params b r m) (cover : CheckCover p lib H)
    (stage : Stage p lib H cell c r m u heap) (wish : Wish r u) (u24 : u 24 = 0#64)
    (room : ∃ k, H.room m (k + (c + (rootCost b.txs.val.length + 4))))
    (bad : ∀ u heap, Halted p lib H cell (c + (rootCost b.txs.val.length + 4)) r m u heap →
      u 24 = 0#64 → r 14 ≠ 0#64 → ¬b.MerkleChecked → RejectedState p H (r 11) 5#64 m heap →
      Leads p lib ⟨coreRV64CheckBlockBase + 216#64, u, heap⟩ post)
    (next : ∀ u heap, Site p H params b r heap → Later p m heap →
      Since H [] (early r) (c + (rootCost b.txs.val.length + 4)) m heap →
      Stage p lib H cell 0 r heap u heap → Wish r u → u 24 = 0#64 →
      (r 14 = 0#64 ∨ b.MerkleChecked) →
      Leads p lib ⟨coreRV64CheckBlockBase + 82#64, u, heap⟩ post) :
    Leads p lib ⟨coreRV64CheckBlockBase + 78#64, u, heap⟩ post := by
  have stack := site.stack
  have stackTaken := stage.step.owned site.stackTaken
  have stateGap := site.stateGap
  have flagGap := site.flagGap
  have flagState := site.flagState
  have flags := site.flags stage.step
  obtain ⟨saved, ⟨u2, u9, u20, kept⟩, later, first, fresh⟩ := stage
  obtain ⟨u8, u18, u19⟩ := wish
  have code := saved.code
  have code' := code .checkBlock
  have host := saved.host
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, _⟩ := host
  rv_run code' 82 560
  refine leads_branch (fun none => ?_) fun want => ?_
  · have base := first.less (d := c + (rootCost b.txs.val.length + 4)) (Nat.le_add_right ..)
    refine next _ heap (site.after later first fresh (flags.1 ▸ site.passed.value)
      (flags.2 ▸ site.rooted.value)) later
      (base.parts fun q mem => ⟨q, List.mem_cons_of_mem _ mem, .refl⟩)
      ⟨saved, ?_, .refl, .refl, fresh⟩ ?_ ?_ (.inl (by rv_fact))
    · constructor
      case kept => rv_keeps
      all_goals rv_fact
    · constructor <;> rv_fact
    · rv_fact
  · have flagOwn := site.rooted.own
    have flag : Flag p H (r 10 + 106#64) b.MerkleChecked heap :=
      ⟨flagOwn, first.owned site.rooted.taken, flags.2 ▸ site.rooted.value⟩
    have header := site.header.frozen later
    have txs := site.txs.frozen later
    have texts := site.rootTexts.frozen later
    have few := site.few
    have old : Later p heap heap := .refl
    have place (q : Nat → Word) (q1 : (q 1).toNat % 2 = 0) (q2 : q 2 = r 2 - 368#64)
        (q10 : q 10 = r 10) (q11 : q 11 = r 11) : RootCheckSite p H b q heap := by
      refine ⟨q1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, texts, few⟩ <;> simp only [q2, q10, q11]
      · region
      · exact taken_part stackTaken (by region)
      · exact header
      · exact txs
      · exact flag
      · region
      · exact fresh
      · region
    rv_run code'
    rv_heap (leads_checkMerkleRoot (cell := cell) host code cover (place _ ?_ ?_ ?_ ?_)
      (first.left room)) with q out same keeps judged
    have still := fixed_copy old guardFixed
    have frame := site.stackTaken
    have own := first.owned (taken_part frame (show Part (r 2 - 120#64, 120) _ by region))
    rcases judged with ⟨good, q10, step⟩ | ⟨wrong, q10, step, rejected⟩
    · have saved := saved.copied host code (step.copy own (by simpa using ⟨by region, by region⟩))
        still
      have fresh := fresh.since step (by
        simpa using ⟨(flagState.mono_right (by region)).symm, stateGap.mono (by region)⟩)
      have copy := step.copy (first.owned site.passed.taken)
        (by simpa using ⟨by region, by region⟩)
      rv_run code' 82
      have total : Since H [] (early r) (c + (rootCost b.txs.val.length + 4)) m out :=
        (first.parts fun q mem => ⟨q, List.mem_cons_of_mem _ mem, .refl⟩).trans step (by simp)
          (by
            simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
              or_false, forall_eq_or_imp, forall_eq]
            exact ⟨.inl ⟨(r 10 + 106#64, 1), by simp, .refl⟩,
              .inl ⟨(r 2 - 16752#64, 16752), by simp, by region⟩⟩)
      have passed : readLE out (r 10 + 104#64) 1 = readLE m (r 10 + 104#64) 1 :=
        .trans (by rv_fact) flags.1
      refine next _ out (site.after later total fresh (passed ▸ site.passed.value) fun _ => good)
        later total ⟨saved, ?_, .refl, .refl, fresh⟩ ?_ ?_ (.inr good)
      · constructor
        case kept => rv_keeps
        all_goals rv_fact
      · constructor <;> rv_fact
      · rv_fact
    · have saved := saved.copied host code (step.copy own
        (by simpa using ⟨(stateGap.mono (by region)).symm, by region⟩)) still
      rv_run code'
      rv_run code' 216
      refine bad _ out ⟨saved, ?_, ?_, ?_, later, first.trans step (by simp) ?_⟩ ?_ (by rv_fact)
        wrong (rejected.before first)
      case refine_3 => rv_keeps
      case refine_4 => simpa using ⟨.inl (.inl .refl), .inl (.inr (by region))⟩
      all_goals rv_fact

end BtcLean.Impl.ISA.RV64.Chain.CheckBlock
