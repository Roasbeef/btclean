import BtcLean.Impl.ISA.RV64.Chain.HashWords
import BtcLean.Impl.ISA.RV64.Chain.MerkleFrame
import BtcLean.Impl.ISA.X86.Chain.BlockHash
import BtcLean.Impl.ISA.X86.Chain.CheckHeader.Reject
import BtcLean.Impl.ISA.X86.Chain.CheckProofOfWork

/-!
  # CheckBlockHeader in Core on x86-64

  `CheckBlockHeader` hashes a header and checks the proof of work. The caller
  can switch the check off. A failure is recorded in the state.

  Checked claims:
  * `leads_checkBlockHeader`: the function returns true exactly if the check is
    off or the header has the proof of work that its bits ask for. Otherwise the
    state records `BLOCK_INVALID_HEADER`.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.RV64.Chain
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CheckHeader
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs : Word} {m heap : Memory}
  {r u : Nat → Word} {f g : Flags} {params : PowParams} {x : BlockHeader}

private theorem narrow_low (a : Word) :
    ((a.setWidth 32).setWidth 64).setWidth 8 = a.setWidth 8 := by simp

/-- The function has answered. -/
private abbrev Answered (H : Heap (UserData p)) (params : PowParams) (x : BlockHeader)
    (r : Nat → Word) (f : Flags) (m : Memory) (fs : Word) : State → Prop :=
  Handed H ⟨coreAMD64CheckBlockHeaderBase, r, f, m, fs⟩ [(r 6, 72), (r 4 - 4424#64, 4424)]
    fun q heap => Since H [] [(r 6, 72), (r 4 - 4424#64, 4424)] 4 m heap ∧
      if (r 1).setWidth 8 = 0#8 ∨ params.checkProofOfWork x.hash x.bits = true then
        (q 0).setWidth 8 = 1#8 ∧ FreshState (user p) H (r 6) heap
      else (q 0).setWidth 8 = 0#8 ∧ RejectedState (user p) H (r 6) 4#64 m heap ∧
        ShortState (r 6) heap

set_option maxRecDepth 65536 in
/-- The epilogue returns the low byte of RBX. -/
private theorem leave (host : Host p lib fs) (site : Site p H params x r m)
    (frame : Frame p fs r m u heap)
    (since : Since H [] [(r 6, 72), (r 4 - 4424#64, 4424)] 4 m heap)
    (ok : if (r 1).setWidth 8 = 0#8 ∨ params.checkProofOfWork x.hash x.bits = true then
        (u 3).setWidth 8 = 1#8 ∧ FreshState (user p) H (r 6) heap
      else (u 3).setWidth 8 = 0#8 ∧ RejectedState (user p) H (r 6) 4#64 m heap ∧
        ShortState (r 6) heap) :
    Leads p lib ⟨coreAMD64CheckBlockHeaderBase + 35#64, u, g, heap, fs⟩
      (Answered H params x r f m fs) := by
  obtain ⟨guard, guardFixed, keep, _, _⟩ := host
  have ⟨link', _, top, stack, _, _, _, _, _, _⟩ := site
  obtain ⟨header, u4, kept, forward, link, s13, s12, s5, s3, sg⟩ := frame
  have code' := header .checkBlockHeader
  x_run code'
  x_run code'
  refine handed_back (by x_fact) (by x_fact) (by x_keeps) (by x_side) since.keeps ⟨since, ?_⟩
  simpa only [↓readPut, narrow_low] using ok

/-- The places of a rejection. -/
private theorem desk (site : Site p H params x r m)
    (step : Since H [] [(r 4 - 4424#64, 4424)] 0 m heap) :
    Desk (user p) H (places r) (r 4 - 152#64) (r 6) (r 4 - 120#64) (r 4 - 152#64) heap := by
  have ⟨_, _, _, stack, stackTaken, _, _, state, stateGap, _⟩ := site
  have taken := step.owned stackTaken
  have object : Owned (reads p) (writes p) 8 (r 6, 72) := state.object
  have low : r 4 - 152#64 - 4272#64 = r 4 - 4424#64 := by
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
      | (change Owned (reads p) (writes p) _ _; region)

set_option maxRecDepth 65536 in
/-- `CheckBlockHeader` checks the proof of work of the header RDI if CL is not
zero. -/
theorem leads_checkBlockHeader (host : Host p lib fs) (code : HeaderCode p m)
    (cover : HeaderCover p lib H) (site : Site p H params x r m)
    (room : ∃ k, H.room m (k + 4)) :
    Leads p lib ⟨coreAMD64CheckBlockHeaderBase, r, f, m, fs⟩ (Answered H params x r f m fs) := by
  have ⟨link, df, top, stack, stackTaken, header, pow, state, stateGap, texts⟩ := site
  have ⟨guard, guardFixed, keep, bytes, _⟩ := host
  have ⟨object, _, _, _, _, bits, _⟩ := header
  have ⟨shown, fixed⟩ := object.user
  have ⟨shown', fixed'⟩ := pow.fields.user
  obtain ⟨code, uint, text, hasher⟩ := code
  have quiet (out : Memory) (changes : Changes [(r 4 - 4424#64, 4424)] m out) :
      Since H [] [(r 4 - 4424#64, 4424)] 0 m out :=
    .changes changes (by simpa using stackTaken.head 4424 (by decide))
  have accept (u : Nat → Word) (g : Flags) (heap : Memory) (frame : Frame p fs r m u heap)
      (u3 : (u 3).setWidth 8 = 1#8) (changes : Changes [(r 4 - 4424#64, 4424)] m heap)
      (yes : (r 1).setWidth 8 = 0#8 ∨ params.checkProofOfWork x.hash x.bits = true) :
      Leads p lib ⟨coreAMD64CheckBlockHeaderBase + 35#64, u, g, heap, fs⟩
        (Answered H params x r f m fs) := by
    have step := quiet heap changes
    refine leave host site frame ((step.parts (by simpa using .inr .refl)).less (by decide)) ?_
    rw [ite_eq_left yes]
    exact ⟨u3, state.since step (by simpa using stateGap.mono (.head (by decide)))⟩
  have code' := code .checkBlockHeader
  x_run code' 35
  refine leads_branch (fun off => ?_) fun on => ?_
  · x_run code' 35
    refine accept _ _ _ ?_ ?_ ?_ (.inl off)
    · constructor <;> x_fact
    · simp only [↓readPut]
      decide
    · region
  · x_run code' 35
    x_call leads_blockHash host cover.hasher (x := x) with q heap changes ⟨_, hash⟩
    have code' := code .checkBlockHeader
    x_run code'
    x_call leads_checkProofOfWork host (hash := x.hash) (bits := x.bits) (params := params)
      (limit := by simp only [↓readPut]; exact pow.limit)
      (arg := by simp only [↓readPut, narrow_wide])
      (bytes := spells_copy hash fun i lt => words_same (by x_fact)
        (by x_fact) (by x_fact) (by x_fact) i (by rwa [show x.hash.bytes.length = 32 from
          x.hash.length_val] at lt)) with q heap changes result
    have code' := code .checkBlockHeader
    by_cases work : params.checkProofOfWork x.hash x.bits = true
    rotate_left
    · rw [Bool.not_eq_true] at work
      have low : (q 0).setWidth 8 = 0#8 := result.trans (by rw [work]; decide)
      x_run code' 144
      refine leads_branch (fun _ => ?_) fun no => absurd low no
      have step := quiet heap (by region)
      refine leads_reject host cover (m := m) (r := r) text ?_ ?_ ?_ (desk site step)
        (state.since step (by simpa using stateGap.mono (.head (by decide)))) texts
        (room.imp fun k all => step.room _ all)
        (taken_part (step.owned stackTaken) (by region)) (by region)
        fun v g out frame v3 since rejected short => ?_
      · constructor <;> x_fact
      · simpa only [↓readPut, narrow_low] using low
      · x_fact
      have all : Since H [] [(r 6, 72), (r 4 - 4424#64, 4424)] 4 m out := by
        refine (step.parts (by simpa using .inr .refl)).trans since (by simp) ?_ |>.less (by decide)
        simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
          forall_eq_or_imp, forall_eq]
        exact ⟨.inl (.inl .refl), .inl (.inr (by region)), .inl (.inr (by region)),
          .inl (.inr (by region))⟩
      refine leave host site frame all ?_
      rw [ite_eq_right (by simp [on, work])]
      exact ⟨v3, rejected.before step, short⟩
    · have low : (q 0).setWidth 8 ≠ 0#8 := by
        rw [result, work]
        decide
      x_run code' 30
      refine leads_branch (fun no => absurd no low) fun _ => ?_
      x_run code' 35
      refine accept _ _ _ ?_ ?_ ?_ (.inr work)
      · constructor <;> x_fact
      · simp only [↓readPut]
        decide
      · region

end BtcLean.Impl.ISA.X86.Chain
