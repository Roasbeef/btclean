import BtcLean.Impl.ISA.X86.Chain.CheckBlock.Frame
import BtcLean.Impl.ISA.X86.Chain.CheckBlockHeader
import BtcLean.Impl.ISA.X86.Chain.CheckMerkleRoot

/-!
  # The first two checks of CheckBlock in Core on x86-64

  The function returns true at once if the block has passed all checks before. Otherwise it
  calls `CheckBlockHeader` and, if the caller wants it, `CheckMerkleRoot`.

  Checked claims:
  * `start`: the first instructions and the check of the header.
  * `rooted`: the check of the merkle root.
-/

namespace BtcLean.Impl.ISA.X86.Chain.CheckBlock

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Flag FreshState Later RejectedState Since fixed_copy rootCost
  taken_part)
open BtcLean.Impl.ISA.RV64.Chain.CheckBlock (Passed Work)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {m heap : Memory}
  {r u : Nat → Word} {fs : Word} {params : PowParams} {b : BtcLean.Block} {f g : Flags}
  {post : State → Prop} {c : Nat}

private theorem byte_byte (a : Word) :
    ((a.setWidth 8).setWidth 64).setWidth 8 = a.setWidth 8 := by simp

private theorem half_byte (a : Word) :
    ((a.setWidth 32).setWidth 64).setWidth 8 = a.setWidth 8 := by simp

set_option maxRecDepth 65536 in
/-- The first instructions and the check of the header. -/
theorem start (site : Site p H params b r m) (host : Host p lib fs) (code : HeaderCode p m)
    (cover : HeaderCover p lib H) (room : ∃ k, H.room m (k + 4))
    (known : ∀ u g heap, Halted p H fs 1#64 0 r m u heap → FreshState (user p) H (r 6) heap →
      readLE m (r 7 + 104#64) 1 ≠ 0#64 →
      Leads p lib ⟨coreAMD64CheckBlockBase + 64#64, u, g, heap, fs⟩ post)
    (bad : ∀ u g heap, Halted p H fs 0#64 4 r m u heap → (r 1).setWidth 8 ≠ 0#8 →
      ¬Work params b → RejectedState (user p) H (r 6) 4#64 m heap →
      Leads p lib ⟨coreAMD64CheckBlockBase + 64#64, u, g, heap, fs⟩ post)
    (next : ∀ u g heap, Stage p H fs 4 r m u heap → Wish r u → u 3 = r 7 → u 14 = 0#64 →
      ((r 1).setWidth 8 = 0#8 ∨ Work params b) →
      Leads p lib ⟨coreAMD64CheckBlockBase + 176#64, u, g, heap, fs⟩ post) :
    Leads p lib ⟨coreAMD64CheckBlockBase, r, f, m, fs⟩ post := by
  have df := site.df
  have stack := site.stack
  have top := site.top
  have stackTaken := site.stackTaken
  have stateGap := site.stateGap
  have flagGap := site.flagGap
  have flagState := site.flagState
  have ⟨⟨netShown, netFixed⟩, unsigned⟩ := site.unsigned
  change Shown (reads p) 1 _ at netShown
  change Fixed (writes p) _ at netFixed
  have flagOwn : Owned (reads p) (writes p) 1 (r 7 + 104#64, 1) := site.passed.own
  have linked := code.text
  have code' := linked .checkBlock
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have later : Later (user p) m m := .refl
  obtain ⟨x, flag, small⟩ : ∃ x, readLE m (r 7 + 104#64) 1 = x ∧ x.toNat < 256 :=
    ⟨_, rfl, by rw [readLE_toNat _ _ (by decide)]; exact number_lt m _ 1⟩
  rw [flag] at known
  x_run code' 50 112
  refine leads_pause (known := fun fin => InsertSaved p fs r m fin ∧
    Changes [(r 4 - 16744#64, 16744)] m fin ∧ Later (user p) m fin ∧ HeaderCode p fin)
    ⟨?_, by region, by assumption, by assumption⟩ ?_
  · constructor <;> x_fact
  clear code' linked code
  rintro fin ⟨saved, stores, later, code⟩
  have inner : Since H [] [(r 4 - 16744#64, 16744)] 0 m fin :=
    .changes stores (by simpa using stackTaken.head 16744 (by decide))
  have fresh := site.state.since inner (by simpa using stateGap.mono (.head (by decide)))
  have code' := saved.code .checkBlock
  refine leads_branch (fun unset => ?_) fun set => ?_
  · have saved' := saved
    obtain ⟨text, back, s15, s14, s13, s12, s5, s3, sg⟩ := saved'
    x_run code'
    refine leads_pause (known := fun out => InsertSaved p fs r m out ∧
      Changes [(r 4 - 16744#64, 16744)] fin out ∧ Later (user p) m out ∧ HeaderCode p out ∧
      readLE out (r 4 - 352#64) 8 = 4288967#64)
      ⟨?_, by region, by assumption, by assumption, by x_fact⟩ ?_
    · constructor <;> x_fact
    clear code' text back s15 s14 s13 s12 s5 s3 sg saved later code fresh inner
    rintro out ⟨saved, more, later, code, ret⟩
    replace stores := stores.trans more
    clear more
    have inner : Since H [] [(r 4 - 16744#64, 16744)] 0 m out :=
      .changes stores (by simpa using stackTaken.head 16744 (by decide))
    have fresh := site.state.since inner (by simpa using stateGap.mono (.head (by decide)))
    have taken := inner.owned stackTaken
    have header := site.header.frozen later
    have pow := site.params.frozen later
    have texts := site.headerTexts.frozen later
    refine leads_known (known := fun w => w 4 = r 4 - 352#64 ∧ w 7 = r 7 ∧ w 6 = r 6 ∧
      w 2 = r 2 ∧ (w 1).setWidth 8 = (r 1).setWidth 8 ∧ Wish r w ∧ w 3 = r 7 ∧ w 5 = r 6 ∧
      w 14 = 0#64 ∧ w 15 = r 2 ∧ Forward w) ⟨by x_fact, by x_fact, by x_fact,
      by x_fact, ?_, ?_, by x_fact, by x_fact, ?_, by x_fact, by x_fact⟩ ?_
    · simp only [↓readPut, byte_byte]
    · constructor <;> simp only [↓readPut, half_byte]
    · x_fact
      rw [unset]
      rfl
    rintro w ⟨w4, w7, w6, w2, w1, wish, w3, w5, w14, w15, df⟩
    have place : CheckHeader.Site p H params b.header w out := by
      refine ⟨?_, df, ?_, ?_, ?_, ?_, ?_, ?_, ?_, texts⟩ <;> simp only [w4, w7, w6, w2]
      · rw [ret, Wide.Canonical]
        decide
      · region
      · region
      · exact taken_part taken (by region)
      · exact header
      · exact pow
      · exact fresh
      · region
    x_heap (leads_checkBlockHeader host code cover place
      (inner.left (c := 0) (by simpa using room))) with q fin same keeps ⟨step, judged⟩
    rw [w6] at judged
    rw [w1] at judged
    rw [w6, show w 4 + 18446744073709547192#64 = r 4 - 4776#64 by rw [w4]; bv_omega] at step
    have total := (inner.parts (T := ranges r) (by simpa using .inr .refl)).trans step
      (by simp) fun q mem => .inl (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
        rcases mem with rfl | rfl
        · exact ⟨_, .head _, .refl⟩
        · exact ⟨(r 4 - 16744#64, 16744), by simp, by region⟩)
    rw [Nat.zero_add] at total
    replace saved := saved.copied host same (step.copy (taken_part taken
      (show Part (r 4 - 64#64, 72) _ by region))
      (by simpa using ⟨(stateGap.mono (by region)).symm, by region⟩))
    have code' := saved.code .checkBlock
    split at judged
    · rename_i good
      obtain ⟨q0, fresh⟩ := judged
      have net := fixed_copy (p := user p) later netFixed
      have unsigned : readLE fin (r 2 + 336#64) 1 = 0#64 := by x_fact
      x_run code' 64
      refine leads_branch (fun zero => absurd (q0.symm.trans zero) (by decide)) fun _ => ?_
      x_run code' 176
      refine next _ _ fin ⟨saved, ?_, later, total, fresh⟩ ?_ (by x_fact) (by x_fact) good
      · constructor <;> x_fact
      · constructor
        · exact (congrArg _ (by x_fact)).trans wish.u12
        · exact (congrArg _ (by x_fact)).trans wish.u13
    · rename_i wrong
      obtain ⟨q0, rejected, _⟩ := judged
      rw [not_or] at wrong
      x_run code' 64
      refine leads_branch (fun _ => ?_) fun some => absurd q0 some
      exact bad _ _ fin ⟨saved, by x_fact, by x_fact, by x_fact, later, total⟩ wrong.1 wrong.2
        (rejected.before inner)
  · x_run code' 64
    refine known _ _ fin ⟨saved, by x_fact, by x_fact, by x_fact, later,
      inner.parts (by simpa using .inr .refl)⟩ fresh fun zero => set (by rw [zero]; rfl)

/-- The ranges that the first two checks change. -/
abbrev early (r : Nat → Word) : List (Word × Nat) := (r 7 + 106#64, 1) :: ranges r

/-- The site is the same after steps of the function that keep the flags valid. -/
theorem Site.after {S : List (Word × Nat)} (site : Site p H params b r m)
    (later : Later (user p) m heap) (back : readLE heap (r 4) 8 = readLE m (r 4) 8)
    (step : Since H [] S c m heap) (fresh : FreshState (user p) H (r 6) heap)
    (one : readLE heap (r 7 + 104#64) 1 ≠ 0#64 → Passed params b)
    (two : readLE heap (r 7 + 106#64) 1 ≠ 0#64 → b.MerkleChecked) :
    Site p H params b r heap :=
  { site with
    link := back ▸ site.link
    stackTaken := step.owned site.stackTaken
    header := site.header.frozen later
    txs := site.txs.frozen later
    passed := ⟨site.passed.own, step.owned site.passed.taken, one⟩
    rooted := ⟨site.rooted.own, step.owned site.rooted.taken, two⟩
    params := site.params.frozen later
    unsigned := ⟨site.unsigned.1, by
      have same := fixed_copy (p := user p) later site.unsigned.1.2
      have := site.unsigned.2
      x_fact⟩
    state := fresh
    headerTexts := site.headerTexts.frozen later
    rootTexts := site.rootTexts.frozen later
    txTexts := site.txTexts.frozen later
    repeated := site.repeated.frozen later
    texts := site.texts.frozen later
    format := site.format.frozen later }

/-- The flags keep their values while the function changes its ranges. -/
theorem Site.flags (site : Site p H params b r m) (step : Since H [] (ranges r) c m heap) :
    readLE heap (r 7 + 104#64) 1 = readLE m (r 7 + 104#64) 1 ∧
      readLE heap (r 7 + 106#64) 1 = readLE m (r 7 + 106#64) 1 := by
  have flagGap := site.flagGap
  have flagState := site.flagState
  have one := step.copy site.passed.taken (by simpa using ⟨by region, by region⟩)
  have two := step.copy site.rooted.taken (by simpa using ⟨by region, by region⟩)
  exact ⟨by x_fact, by x_fact⟩

set_option maxRecDepth 65536 in
/-- The check of the merkle root, if the caller wants it. The next checks start with the memory
that it leaves. -/
theorem rooted (site : Site p H params b r m) (host : Host p lib fs)
    (cover : RootCheckCover p lib H)
    (stage : Stage p H fs c r m u heap) (wish : Wish r u) (u3 : u 3 = r 7) (u14 : u 14 = 0#64)
    (room : ∃ k, H.room m (k + (c + (rootCost b.txs.val.length + 4))))
    (bad : ∀ u g heap, Halted p H fs 0#64 (c + (rootCost b.txs.val.length + 4)) r m u heap →
      (r 8).setWidth 8 ≠ 0#8 → ¬b.MerkleChecked →
      RejectedState (user p) H (r 6) 5#64 m heap →
      Leads p lib ⟨coreAMD64CheckBlockBase + 64#64, u, g, heap, fs⟩ post)
    (next : ∀ u g heap, Site p H params b r heap → Later (user p) m heap →
      Since H [] (early r) (c + (rootCost b.txs.val.length + 4)) m heap →
      Stage p H fs 0 r heap u heap → Wish r u → u 3 = r 7 → u 14 = 0#64 →
      ((r 8).setWidth 8 = 0#8 ∨ b.MerkleChecked) →
      Leads p lib ⟨coreAMD64CheckBlockBase + 185#64, u, g, heap, fs⟩ post) :
    Leads p lib ⟨coreAMD64CheckBlockBase + 176#64, u, g, heap, fs⟩ post := by
  have flags := site.flags stage.step
  obtain ⟨saved, ⟨u4, u5, df⟩, later, first, fresh⟩ := stage
  have ⟨u12, u13⟩ := wish
  have code' := saved.code .checkBlock
  x_run code' 185 736
  rw [u13]
  refine leads_branch (fun none => ?_) fun want => ?_
  · have base := first.less (d := c + (rootCost b.txs.val.length + 4)) (Nat.le_add_right ..)
    have saved' : InsertSaved p fs r heap heap := { saved with link := rfl }
    refine next _ _ heap (site.after later saved.link first fresh (flags.1 ▸ site.passed.value)
      (flags.2 ▸ site.rooted.value)) later
      (base.parts fun q mem => ⟨q, List.mem_cons_of_mem _ mem, .refl⟩)
      ⟨saved', ⟨by x_fact, by x_fact, by x_fact⟩, .refl, .refl, fresh⟩ ?_ (by x_fact) (by x_fact)
      (.inl none)
    constructor <;> simpa only [↓readPut]
  have stack := site.stack
  have stackTaken := site.stackTaken
  have stateGap := site.stateGap
  have flagGap := site.flagGap
  have flagState := site.flagState
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have saved' := saved
  obtain ⟨code, back, s15, s14, s13, s12, s5, s3, sg⟩ := saved'
  x_run code'
  refine leads_pause (known := fun out => InsertSaved p fs r m out ∧
    Changes [(r 4 - 352#64, 8)] heap out ∧ Later (user p) m out ∧
    readLE out (r 4 - 352#64) 8 = 4289579#64)
    ⟨?_, by region, by assumption, by x_fact⟩ ?_
  · constructor <;> x_fact
  clear code' code back s15 s14 s13 s12 s5 s3 sg saved later
  rintro out ⟨saved, stores, later, ret⟩
  have low : Part (r 4 - 352#64, 8) (r 4 - 16744#64, 16744) := by region
  have pushed : Since H [] [(r 4 - 352#64, 8)] 0 heap out := .changes stores (by
    simpa using first.owned (taken_part stackTaken (low.trans (.head (by decide)))))
  replace fresh := fresh.since pushed
    (by simpa using stateGap.mono (low.trans (.head (by decide))))
  replace first : Since H [] (ranges r) c m out := first.trans (d := 0) pushed (by simp)
    (by simpa using .inl (.inr low))
  clear pushed stores
  replace flags := site.flags first
  have taken := first.owned stackTaken
  have header := site.header.frozen later
  have txs := site.txs.frozen later
  have texts := site.rootTexts.frozen later
  have few := site.few
  have flagOwn := site.rooted.own
  have flag : Flag (user p) H (r 7 + 106#64) b.MerkleChecked out :=
    ⟨flagOwn, first.owned site.rooted.taken, flags.2 ▸ site.rooted.value⟩
  refine leads_known (known := fun w => w 4 = r 4 - 352#64 ∧ w 7 = r 7 ∧ w 6 = r 6 ∧
    Wish r w ∧ w 3 = r 7 ∧ w 5 = r 6 ∧ w 14 = 0#64 ∧ Forward w) ⟨by x_fact, by x_fact, by x_fact,
    ?_, by x_fact, by x_fact, by x_fact, by x_fact⟩ ?_
  · constructor <;> simpa only [↓readPut]
  rintro w ⟨w4, w7, w6, wish, w3, w5, w14, df⟩
  have place : RootCheckSite p H b w out := by
    refine ⟨?_, df, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, texts, few⟩ <;> simp only [w4, w7, w6]
    · rw [ret, Wide.Canonical]
      decide
    · region
    · region
    · exact taken_part taken (by region)
    · exact header
    · exact txs
    · exact flag
    · region
    · exact fresh
    · region
  x_heap (leads_checkMerkleRoot host saved.code cover place (first.left room))
    with q fin same keeps judged
  rw [w7, w6, show w 4 + 18446744073709547000#64 = r 4 - 4968#64 by rw [w4]; bv_omega] at judged
  have own := first.owned (taken_part stackTaken (show Part (r 4 - 64#64, 72) _ by region))
  rcases judged with ⟨good, q0, step⟩ | ⟨wrong, q0, step, rejected⟩
  · replace saved := saved.copied host same
      (step.copy own (by simpa using ⟨by region, by region⟩))
    have code' := saved.code .checkBlock
    have back := saved.link
    replace fresh := fresh.since step (by
      simpa using ⟨(flagState.mono_right (by region)).symm, stateGap.mono (by region)⟩)
    have copy := step.copy (first.owned site.passed.taken)
      (by simpa using ⟨by region, by region⟩)
    x_run code' 185
    refine leads_branch (fun zero => absurd (q0.symm.trans zero) (by decide)) fun _ => ?_
    have total : Since H [] (early r) (c + (rootCost b.txs.val.length + 4)) m fin :=
      (first.parts fun q mem => ⟨q, List.mem_cons_of_mem _ mem, .refl⟩).trans step (by simp)
        (by
          simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
            or_false, forall_eq_or_imp, forall_eq]
          exact ⟨.inl ⟨(r 7 + 106#64, 1), by simp, .refl⟩,
            .inl ⟨(r 4 - 16744#64, 16744), by simp, by region⟩⟩)
    have passed : readLE fin (r 7 + 104#64) 1 = readLE m (r 7 + 104#64) 1 :=
      .trans (by x_fact) flags.1
    refine next _ _ fin (site.after later back total fresh (passed ▸ site.passed.value)
      fun _ => good) later total ⟨{ saved with link := rfl }, ⟨by x_fact, by x_fact, by x_fact⟩,
        .refl, .refl, fresh⟩ ?_ (by x_fact) (by x_fact) (.inr good)
    constructor
    · exact (congrArg _ (by x_fact)).trans wish.u12
    · exact (congrArg _ (by x_fact)).trans wish.u13
  · replace saved := saved.copied host same
      (step.copy own (by simpa using ⟨(stateGap.mono (by region)).symm, by region⟩))
    have code' := saved.code .checkBlock
    x_run code' 185
    refine leads_branch (fun _ => ?_) fun some => absurd q0 some
    x_run code' 64
    refine bad _ _ fin ⟨saved, by x_fact, by x_fact, by x_fact, later, first.trans step (by simp)
      ?_⟩ want wrong (rejected.before first)
    simpa using ⟨.inl (.inl .refl), .inl (.inr (by region))⟩

end BtcLean.Impl.ISA.X86.Chain.CheckBlock
