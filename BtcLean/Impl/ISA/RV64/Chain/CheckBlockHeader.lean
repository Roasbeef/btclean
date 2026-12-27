import BtcLean.Impl.ISA.RV64.Chain.BlockHash
import BtcLean.Impl.ISA.RV64.Chain.CheckHeader.Reject
import BtcLean.Impl.ISA.RV64.Chain.CheckProofOfWork
import BtcLean.Impl.ISA.RV64.Chain.HashWords
import BtcLean.Impl.ISA.RV64.Chain.MerkleFrame

/-!
  # CheckBlockHeader in Core on RV64

  `CheckBlockHeader` hashes a header and checks the proof of work. The caller
  can switch the check off. A failure is recorded in the state.

  Checked claims:
  * `leads_checkBlockHeader`: the function returns true exactly if the check is
    off or the header has the proof of work that its bits ask for. Otherwise the
    state records `BLOCK_INVALID_HEADER`.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSpend (Data)
open CheckHeader
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {cell : Word} {m heap : Memory}
  {r u : Nat → Word} {params : PowParams} {x : BlockHeader}

set_option maxRecDepth 65536 in
/-- The epilogue returns register 8. -/
private theorem leave {v : Word} {post : State → Prop} (frame : Frame p lib cell r u heap)
    (stack : Owned p.readable p.writable 16 (r 2 - 4720#64, 4720)) (u8 : u 8 = v)
    (next : ∀ q, q 10 = v → q 2 = r 2 → Keeps CoreSha.saved q r →
      Leads p lib ⟨r 1 &&& 18446744073709551614#64, q, heap⟩ post) :
    Leads p lib ⟨coreRV64CheckBlockHeaderBase + 34#64, u, heap⟩ post := by
  obtain ⟨host, code, u2, u18, kept, s1, s8, s9, s18, s19, s20, sg⟩ := frame
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, null⟩ := host
  have code' := code.header .checkBlockHeader
  rv_run code'
  rv_run code'
  refine next _ ?_ ?_ ?_
  · rv_fact
  · rv_fact
  · rv_keeps

/-- The places of a rejection. -/
private theorem desk (site : Site p H params x r m)
    (step : Since H [] [(r 2 - 4720#64, 4720)] 0 m heap) :
    Desk p H (places r) (r 2 - 208#64) (r 11) (r 2 - 152#64) (r 2 - 120#64) heap := by
  have ⟨_, stack, stackTaken, _, _, state, stateGap, _⟩ := site
  have taken := step.owned stackTaken
  have object := state.object
  have low : r 2 - 208#64 - 4272#64 = r 2 - 4480#64 := by
    rw [BitVec.sub_sub]
    rfl
  constructor
  case stackIn => exact ⟨_, by simp, .refl⟩
  case stateIn => exact ⟨_, .head _, .refl⟩
  case oneIn => exact ⟨_, by simp, .refl⟩
  case twoIn => exact ⟨_, by simp, .refl⟩
  all_goals
    try rw [low]
    first
      | region
      | exact step.owned state.taken
      | exact taken_part taken (by region)

set_option maxRecDepth 65536 in
/-- `CheckBlockHeader` checks the proof of work of the header A0 if A3 is not
zero. After a rejection the reason and the message are short. -/
theorem leads_headerChecked (host : Host p lib cell m) (code : HeaderCode p m)
    (cover : HeaderCover p lib H) (site : Site p H params x r m)
    (room : ∃ k, H.room m (k + 4)) :
    Leads p lib ⟨coreRV64CheckBlockHeaderBase, r, m⟩
      (Handed H ⟨coreRV64CheckBlockHeaderBase, r, m⟩ [(r 11, 72), (r 2 - 4720#64, 4720)]
        fun q heap => Since H [] [(r 11, 72), (r 2 - 4720#64, 4720)] 4 m heap ∧
          if r 13 = 0#64 ∨ params.checkProofOfWork x.hash x.bits = true then
            q 10 = 1#64 ∧ FreshState p H (r 11) heap
          else q 10 = 0#64 ∧ RejectedState p H (r 11) 4#64 m heap ∧ ShortState (r 11) heap) := by
  have ⟨link, stack, stackTaken, header, pow, state, stateGap, texts⟩ := site
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes, null⟩ := host
  have ⟨⟨shown, fixed⟩, _, _, _, _, bits, _⟩ := header
  have ⟨⟨shown', fixed'⟩, _, _, _, _, _, _, _, _, _⟩ := pow
  have quiet (out : Memory) (changes : Changes [(r 2 - 4720#64, 4720)] m out) :
      Since H [] [(r 11, 72), (r 2 - 4720#64, 4720)] 4 m out ∧ FreshState p H (r 11) out := by
    have step : Since H [] [(r 2 - 4720#64, 4720)] 0 m out :=
      .changes changes (by simpa using stackTaken)
    exact ⟨(step.parts (by simpa using .inr .refl)).less (by decide),
      state.since step (by simpa using stateGap)⟩
  have accept (u : Nat → Word) (heap : Memory) (frame : Frame p lib cell r u heap)
      (u8 : u 8 = 1#64) (changes : Changes [(r 2 - 4720#64, 4720)] m heap)
      (yes : r 13 = 0#64 ∨ params.checkProofOfWork x.hash x.bits = true) :
      Leads p lib ⟨coreRV64CheckBlockHeaderBase + 34#64, u, heap⟩
        (Handed H ⟨coreRV64CheckBlockHeaderBase, r, m⟩ [(r 11, 72), (r 2 - 4720#64, 4720)]
          fun q heap => Since H [] [(r 11, 72), (r 2 - 4720#64, 4720)] 4 m heap ∧
            if r 13 = 0#64 ∨ params.checkProofOfWork x.hash x.bits = true then
              q 10 = 1#64 ∧ FreshState p H (r 11) heap
            else q 10 = 0#64 ∧ RejectedState p H (r 11) 4#64 m heap ∧ ShortState (r 11) heap) := by
    obtain ⟨since, fresh⟩ := quiet heap changes
    refine leave frame stack u8 fun q q10 top kept => ?_
    refine handed_back link rfl top kept since.keeps ⟨since, ?_⟩
    rw [ite_eq_left yes]
    exact ⟨q10, fresh⟩
  have code' := code.header .checkBlockHeader
  rv_run code' 34
  refine leads_branch (fun off => ?_) fun on => ?_
  · rv_run code' 34
    refine accept _ _ ?_ ?_ ?_ (.inl off)
    · constructor <;> rv_fact
    · rv_fact
    · region
  · rv_run code' 34
    rv_call leads_blockHash host code.header cover.hasher code.hasher (x := x)
      with q heap changes ⟨_, hash⟩
    have code' := code.header .checkBlockHeader
    rv_run code'
    rv_call leads_checkProofOfWork host code.header code.uint (hash := x.hash) (bits := x.bits)
      (params := params) (limit := by simp only [↓readPut]; exact pow.limit)
      (arg := by rv_fact; rw [narrow_signed])
      (bytes := spells_copy hash fun i lt => words_same (by rv_fact)
        (by rv_fact) (by rv_fact) (by rv_fact) i (by rwa [show x.hash.bytes.length = 32 from
          x.hash.length_val] at lt)) with q heap changes result
    have code' := code.header .checkBlockHeader
    by_cases work : params.checkProofOfWork x.hash x.bits = true
    rotate_left
    · rw [Bool.not_eq_true] at work
      rw [work] at result
      rv_run code' 34 116
      have step : Since H [] [(r 2 - 4720#64, 4720)] 0 m heap :=
        .changes (by region) (by simpa using stackTaken)
      have taken := step.owned stackTaken
      have room : ∃ k, H.room heap (k + 4) := room.imp fun k all => step.room _ all
      refine (leads_reject (r := r) (cell := cell) (H := H) cover ?_ ?_ ?_ (desk site step)
        (state.since step (by simpa using stateGap)) (by assumption) room
        (taken_part taken (by region)) ?_).bind ?_
      · constructor <;> rv_fact
      · rv_fact
        rfl
      · rv_fact
      · region
      rintro ⟨_, v, out⟩ ⟨rfl, frame, v8, since, rejected, short⟩
      have all : Since H [] [(r 11, 72), (r 2 - 4720#64, 4720)] 4 m out := by
        refine (step.parts (by simpa using .inr .refl)).trans since (by simp) ?_ |>.less (by decide)
        simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
          forall_eq_or_imp, forall_eq]
        exact ⟨.inl (.inl .refl), .inl (.inr (by region)), .inl (.inr (by region)),
          .inl (.inr (by region))⟩
      refine leave frame stack v8 fun q q10 top kept => ?_
      refine handed_back link rfl top kept all.keeps ⟨all, ?_⟩
      rw [ite_eq_right (by simp [on, work])]
      exact ⟨q10, rejected.before step, short⟩
    · rw [work] at result
      rv_run code' 34 116
      rv_run code' 34
      refine accept _ _ ?_ ?_ ?_ (.inr work)
      · constructor <;> rv_fact
      · rv_fact
      · region

/-- `CheckBlockHeader` checks the proof of work of the header A0 if A3 is not
zero. -/
theorem leads_checkBlockHeader (host : Host p lib cell m) (code : HeaderCode p m)
    (cover : HeaderCover p lib H) (site : Site p H params x r m)
    (room : ∃ k, H.room m (k + 4)) :
    Leads p lib ⟨coreRV64CheckBlockHeaderBase, r, m⟩
      (Handed H ⟨coreRV64CheckBlockHeaderBase, r, m⟩ [(r 11, 72), (r 2 - 4720#64, 4720)]
        fun q heap => Since H [] [(r 11, 72), (r 2 - 4720#64, 4720)] 4 m heap ∧
          if r 13 = 0#64 ∨ params.checkProofOfWork x.hash x.bits = true then
            q 10 = 1#64 ∧ FreshState p H (r 11) heap
          else q 10 = 0#64 ∧ RejectedState p H (r 11) 4#64 m heap) := by
  refine (leads_headerChecked host code cover site room).mono fun t ⟨back, keeps, step, judged⟩ =>
    ⟨back, keeps, step, ?_⟩
  split at judged <;> rename_i known
  · rw [ite_eq_left known]
    exact judged
  · rw [ite_eq_right known]
    exact ⟨judged.1, judged.2.1⟩

end BtcLean.Impl.ISA.RV64.Chain
