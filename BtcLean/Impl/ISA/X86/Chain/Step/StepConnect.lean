import BtcLean.Impl.ISA.X86.Chain.Step.StepTip

/-!
  # The loop that connects blocks in Core's chain activation on x86-64

  Checked claims:
  * `leads_stepConnect`: the program connects blocks of the branch until the new tip has more work
    than the old one, or until the tip is the best candidate, or until a block fails.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {W : NodeRest H} {K : ChainPlace}
  {A : StepPlace} {fits : List Word → Word → Prop} {fs t x y b : Word}
  {a c h i k l n cap bound total : Nat} {r u : Nat → Word} {g : Flags} {m heap : Memory}
  {V : ChainView} {R ts : List (Word × Nat)} {bs : Branch} {xs : List Word} {S : StepPoint}
  {post : State → Prop}

/-- What the program does after a block has failed. Each entry of the vector is known. -/
abbrev FailExit (p : Permissions) (lib : Library) (H : Heap (UserData p)) (W : NodeRest H)
    (K : ChainPlace) (A : StepPlace) (fits : List Word → Word → Prop) (fs : Word)
    (r : Nat → Word) (m : Memory) (k : Nat) (V : ChainView) (R ts : List (Word × Nat))
    (x y t : Word) (bs : Branch) (a bound : Nat) (post : State → Prop) : Prop :=
  ∀ q g out S b cap xs n e, StepFrame p lib H W K A fs r m V R ts x y t bound b cap xs S q out →
    S.stage = ⟨k, true⟩ → S.mode = 1#64 → S.code ≠ 5#64 →
      Advanced K bs fits V a n (some e) S.view → 0 < xs.length → (∀ d ∈ xs, d ∈ K.known) →
        Leads p lib ⟨coreAMD64ActivateStepBase + 1208#64, q, g, out, fs⟩ post

/-- What the program does after the last block. The tip is the best candidate, or it has more work
than the old tip. -/
abbrev MoreExit (p : Permissions) (lib : Library) (H : Heap (UserData p)) (W : NodeRest H)
    (K : ChainPlace) (A : StepPlace) (fits : List Word → Word → Prop) (fs : Word)
    (r : Nat → Word) (m : Memory) (k : Nat) (V : ChainView) (R ts : List (Word × Nat))
    (x y t : Word) (bs : Branch) (a bound : Nat) (post : State → Prop) : Prop :=
  ∀ q g out S b cap xs n, Climbing p lib H W K A fits fs r m k V R ts x y t bs a n bound b cap xs S
    q out → (n = bs.length ∨
      ∃ e, bs.path[n - 1]? = some e ∧ K.tree.ranks.work t < K.tree.ranks.work e) →
        Leads p lib ⟨coreAMD64ActivateStepBase + 1404#64, q, g, out, fs⟩ post

/-- The program may use more room. -/
private theorem fail_less {d : Nat}
    (exit : FailExit p lib H W K A fits fs r m k V R ts x y t bs a d post) (le : bound ≤ d) :
    FailExit p lib H W K A fits fs r m k V R ts x y t bs a bound post :=
  fun q g out S b cap xs n e frame => exit q g out S b cap xs n e
    { frame with cost := Nat.le_trans frame.cost le }

private theorem more_less {d : Nat}
    (exit : MoreExit p lib H W K A fits fs r m k V R ts x y t bs a d post) (le : bound ≤ d) :
    MoreExit p lib H W K A fits fs r m k V R ts x y t bs a bound post :=
  fun q g out S b cap xs n state => exit q g out S b cap xs n
    { state with cost := Nat.le_trans state.cost le }

/-- The entries of the list are known. -/
private theorem span_known (path : StepPath (user p) K A m V bs a) :
    ∀ d ∈ bs.span i h, d ∈ K.known :=
  fun d mem => path.known d (List.mem_of_mem_take (List.mem_of_mem_drop (List.mem_reverse.mp mem)))

set_option maxRecDepth 65536 in
/-- One round of the loop. The next entry has the height `n`, and `l` entries follow it. -/
private theorem connect_round (entry : StepEntry p lib H W K A fits fs c r m k V R ts x y)
    (path : StepPath (user p) K A m V bs a) (old : t ∈ K.known) (room : ∃ i, H.room m (i + total))
    (enough : bound + c ≤ total) (pos : 0 < i) (low : i ≤ n) (high : h < bs.length)
    (left : n + l = h)
    (state : Climbing p lib H W K A fits fs r m k V R ts x y t bs a n bound b cap (bs.span i h) S
      u heap) (regs : RoundRegs r b h (l + 1) u heap)
    (failed : FailExit p lib H W K A fits fs r m k V R ts x y t bs a (bound + c) post)
    (more : MoreExit p lib H W K A fits fs r m k V R ts x y t bs a (bound + c) post)
    (next : ∀ q g out S', Climbing p lib H W K A fits fs r m k V R ts x y t bs a (n + 1)
      (bound + c) b cap (bs.span i h) S' q out → RoundRegs r b h (l + 1) q out →
        Leads p lib ⟨coreAMD64ActivateStepBase + 1068#64, q, g, out, fs⟩ post) :
    Leads p lib ⟨coreAMD64ActivateStepBase + 1085#64, u, g, heap, fs⟩ post := by
  obtain ⟨e, at_⟩ := path_get (bs := bs) (i := n) (by omega)
  have item : (bs.span i h)[l]? = some e := by
    have := span_get low (by omega) high at_
    rwa [show h - n = l by omega] at this
  refine leads_stepPick entry state item regs fun q g out S' j v w state regs q2 q12 picked => ?_
  refine leads_stepTest entry path at_ (by omega) room enough state regs q2 q12 picked
    fun q g out S' frame stage tested regs => ?_
  refine leads_stepTip entry path at_ old frame stage tested regs
    (fun q g out S' frame stage mode code advanced => failed q g out S' b cap _ n e frame stage mode
      code advanced ?_ (span_known path)) (fun q g out S' state work => more q g out S' b cap _
        (n + 1) state (.inr ⟨e, at_, work⟩)) next
  rw [span_length high]
  omega

/-- The place of the entry before. -/
private theorem word_before : b + (BitVec.ofNat 64 (8 * (l + 1)) + 18446744073709551608#64) =
    b + BitVec.ofNat 64 (8 * l) := by
  rw [Nat.mul_succ, BitVec.ofNat_add]
  generalize BitVec.ofNat 64 (8 * l) = w
  bv_decide

set_option maxRecDepth 65536 in
/-- The end of a round. The program goes to the next entry, or it goes on with the next list. -/
private theorem connect_back (entry : StepEntry p lib H W K A fits fs c r m k V R ts x y)
    (state : Climbing p lib H W K A fits fs r m k V R ts x y t bs a n bound b cap xs S u heap)
    (regs : RoundRegs r b h (l + 1) u heap) (small : l < 2 ^ 31) (limit : h < 2 ^ 31)
    (again : l ≠ 0 → ∀ q g, Climbing p lib H W K A fits fs r m k V R ts x y t bs a n bound b cap xs
      S q heap → RoundRegs r b h l q heap →
        Leads p lib ⟨coreAMD64ActivateStepBase + 1085#64, q, g, heap, fs⟩ post)
    (done : l = 0 → ∀ q g, Climbing p lib H W K A fits fs r m k V R ts x y t bs a n bound b cap xs S
      q heap → q 14 = BitVec.ofNat 64 h →
        Leads p lib ⟨coreAMD64ActivateStepBase + 532#64, q, g, heap, fs⟩ post) :
    Leads p lib ⟨coreAMD64ActivateStepBase + 1068#64, u, g, heap, fs⟩ post := by
  have ⟨guard, guardFixed, keep, bytes, null⟩ := state.here.saved.1
  have ⟨u4, u5, u15, df⟩ := state.regs
  have ⟨u3, u14, begin, aim⟩ := regs
  have stack := entry.stack
  have code' := (entry.act.frozen state.here.run.later) .activateStep
  have less := word_before (b := b) (l := l)
  x_run code' 1085 1632
  rw [less]
  refine leads_branch (fun same => ?_) fun other => ?_
  · have none := ofNat_zero (n := 8 * l) (by omega) (BitVec.add_right_eq_self.mp same)
    x_run code' 532
    exact done (by omega) _ _ { state with regs := ⟨by x_fact, by x_fact, by x_fact, by x_fact⟩ }
      (by x_fact; exact height_word limit)
  · refine again (fun none => other ?_) _ _ { state with regs := ⟨by x_fact, by x_fact, by x_fact,
      by x_fact⟩ } ⟨by x_fact, by x_fact, begin, aim⟩
    rw [none]
    exact BitVec.add_zero b

/-- What the program does after it has connected the blocks of the list. -/
private abbrev LoopNext (p : Permissions) (lib : Library) (H : Heap (UserData p)) (W : NodeRest H)
    (K : ChainPlace) (A : StepPlace) (fits : List Word → Word → Prop) (fs : Word)
    (r : Nat → Word) (m : Memory) (k : Nat) (V : ChainView) (R ts : List (Word × Nat))
    (x y t : Word) (bs : Branch) (a h bound : Nat) (post : State → Prop) : Prop :=
  ∀ q g out S b cap xs, Climbing p lib H W K A fits fs r m k V R ts x y t bs a (h + 1) bound b cap
    xs S q out → q 14 = BitVec.ofNat 64 h →
      Leads p lib ⟨coreAMD64ActivateStepBase + 532#64, q, g, out, fs⟩ post

set_option maxRecDepth 65536 in
/-- The program connects the blocks of the list. -/
private theorem connect_loop (entry : StepEntry p lib H W K A fits fs c r m k V R ts x y)
    (path : StepPath (user p) K A m V bs a) (old : t ∈ K.known) (room : ∃ i, H.room m (i + total))
    {last : Nat} (enough : bound + 3 * c * (l + 1) ≤ last) (fine : last ≤ total) (pos : 0 < i)
    (low : i ≤ n) (high : h < bs.length) (left : n + l = h)
    (state : Climbing p lib H W K A fits fs r m k V R ts x y t bs a n bound b cap (bs.span i h) S
      u heap) (regs : RoundRegs r b h (l + 1) u heap)
    (failed : FailExit p lib H W K A fits fs r m k V R ts x y t bs a last post)
    (more : MoreExit p lib H W K A fits fs r m k V R ts x y t bs a last post)
    (next : LoopNext p lib H W K A fits fs r m k V R ts x y t bs a h last post) :
    Leads p lib ⟨coreAMD64ActivateStepBase + 1085#64, u, g, heap, fs⟩ post := by
  induction l generalizing n bound S u g heap with
  | zero =>
    have short := path.short
    have less : bound + c ≤ last := by omega
    refine connect_round entry path old room (Nat.le_trans less fine) pos low high left state regs
      (fail_less failed less) (more_less more less) fun q g out S' state regs => ?_
    obtain rfl : n = h := left
    exact connect_back entry state regs (by omega) (by omega) (fun no => absurd rfl no)
      fun _ q g state q14 =>
      next q g out S' b cap _ { state with cost := Nat.le_trans state.cost less } q14
  | succ l loop =>
    have short := path.short
    rw [Nat.mul_succ] at enough
    have less : bound + c ≤ last := by omega
    refine connect_round entry path old room (Nat.le_trans less fine) pos low high left state regs
      (fail_less failed less) (more_less more less) fun q g out S' state regs => ?_
    refine connect_back entry state regs (by omega) (by omega) (fun _ q g state regs => ?_) nofun
    exact loop (by omega) (Nat.le_succ_of_le low) (by omega) state regs

set_option maxRecDepth 65536 in
/-- The program has filled the vector, and it starts with the last entry. -/
private theorem connect_list (entry : StepEntry p lib H W K A fits fs c r m k V R ts x y)
    (path : StepPath (user p) K A m V bs a) (old : t ∈ K.known) (room : ∃ i, H.room m (i + total))
    {last : Nat} (enough : bound + 3 * c * (goal n bs.length + 1 - n) ≤ last) (fine : last ≤ total)
    (pos : 0 < n) (less : n < bs.length)
    (failed : FailExit p lib H W K A fits fs r m k V R ts x y t bs a last post)
    (more : MoreExit p lib H W K A fits fs r m k V R ts x y t bs a last post)
    (next : LoopNext p lib H W K A fits fs r m k V R ts x y t bs a (goal n bs.length) last post) :
    ListFilled p lib H W K A fits fs r m k V R ts x y t bs a n bound b cap S post := by
  intro u g heap state aim u3 begin
  have ⟨guard, guardFixed, keep, bytes, null⟩ := state.here.saved.1
  have ⟨u4, u5, u15, df⟩ := state.regs
  have stack := entry.stack
  have code' := (entry.act.frozen state.here.run.later) .activateStep
  have high : goal n bs.length < bs.length := by unfold goal; omega
  have short := path.short
  obtain ⟨l, left⟩ := Nat.exists_eq_add_of_le (show n ≤ goal n bs.length by unfold goal; omega)
  rw [show goal n bs.length + 1 - n = l + 1 by omega] at u3 enough
  x_run code' 1085 890
  rw [ite_eq_right fun same => by
    have := ofNat_zero (n := 8 * (l + 1)) (by omega) (BitVec.add_right_eq_self.mp same)
    omega]
  exact connect_loop entry path old room enough fine pos (Nat.le_refl n) high left.symm { state with
    regs := ⟨by x_fact, by x_fact, by x_fact, by x_fact⟩ } ⟨by x_fact, by x_fact, begin, aim⟩ failed
      more next

/-- The room for `q` blocks of a list and `s` blocks behind it. -/
private theorem budget {q s : Nat} (pos : 0 < q) :
    bound + 1 + 3 * c * q + (3 * c + 1) * s ≤ bound + (3 * c + 1) * (q + s) := by
  rw [Nat.mul_add, Nat.add_mul (3 * c) 1 q]
  omega

/-- The program lists the next blocks and connects them. -/
private theorem connect_part (entry : StepEntry p lib H W K A fits fs c r m k V R ts x y)
    (path : StepPath (user p) K A m V bs a) (old : t ∈ K.known) (room : ∃ i, H.room m (i + total))
    {last : Nat} (enough : bound + (3 * c + 1) * (bs.length - n) ≤ last) (fine : last ≤ total)
    (state : Climbing p lib H W K A fits fs r m k V R ts x y t bs a n bound b cap xs S u heap)
    (u14 : u 14 = BitVec.ofNat 64 (n - 1))
    (failed : FailExit p lib H W K A fits fs r m k V R ts x y t bs a last post)
    (more : MoreExit p lib H W K A fits fs r m k V R ts x y t bs a last post)
    (again : ∀ h d q g out S b cap xs, n ≤ h → h < bs.length →
      d + (3 * c + 1) * (bs.length - (h + 1)) ≤ last →
        Climbing p lib H W K A fits fs r m k V R ts x y t bs a (h + 1) d b cap xs S q out →
          q 14 = BitVec.ofNat 64 h →
            Leads p lib ⟨coreAMD64ActivateStepBase + 532#64, q, g, out, fs⟩ post) :
    Leads p lib ⟨coreAMD64ActivateStepBase + 532#64, u, g, heap, fs⟩ post := by
  have here : bound ≤ last := Nat.le_of_add_right_le enough
  rcases Nat.lt_or_ge n bs.length with less | full
  · obtain ⟨l, left⟩ := Nat.exists_eq_add_of_le (show n ≤ goal n bs.length by unfold goal; omega)
    have high : goal n bs.length < bs.length := by unfold goal; omega
    have cut := budget (bound := bound) (c := c) (s := bs.length - (goal n bs.length + 1))
      (show 0 < goal n bs.length + 1 - n by omega)
    rw [show goal n bs.length + 1 - n + (bs.length - (goal n bs.length + 1)) = bs.length - n by
      omega] at cut
    replace cut := cut.trans enough
    have first : bound + 1 + 3 * c * (goal n bs.length + 1 - n) ≤ last :=
      Nat.le_of_add_right_le cut
    refine leads_stepReserve entry path room (fun _ => (Nat.le_of_add_right_le first).trans fine)
      state u14 (fun _ _ _ none => absurd none (Nat.ne_of_lt less))
        fun q g out S' e cap' pos _ state fit q14 aim => leads_stepFill entry path pos less fit
          state aim q14 (connect_list entry path old room (Nat.le_refl _) (first.trans fine) pos
            less (fail_less failed first) (more_less more first) fun q g out S b cap xs state q14 =>
              again _ _ q g out S b cap xs (by omega) high cut state q14)
  · exact leads_stepReserve entry path room (fun less => absurd less (Nat.not_lt_of_le full)) state
      u14 (fun q g out same state => more q g out S b cap xs n { state with
        cost := Nat.le_trans state.cost here } (.inl same)) fun q g out S' e cap' pos less =>
          absurd less (Nat.not_lt_of_le full)

/-- The program connects blocks of the branch. It needs at most `3 * c + 1` units of the room for
each block. -/
theorem leads_stepConnect (entry : StepEntry p lib H W K A fits fs c r m k V R ts x y)
    (path : StepPath (user p) K A m V bs a) (old : t ∈ K.known) (room : ∃ i, H.room m (i + total))
    {last : Nat} (enough : bound + (3 * c + 1) * (bs.length - n) ≤ last) (fine : last ≤ total)
    (state : Climbing p lib H W K A fits fs r m k V R ts x y t bs a n bound b cap xs S u heap)
    (u14 : u 14 = BitVec.ofNat 64 (n - 1))
    (failed : FailExit p lib H W K A fits fs r m k V R ts x y t bs a last post)
    (more : MoreExit p lib H W K A fits fs r m k V R ts x y t bs a last post) :
    Leads p lib ⟨coreAMD64ActivateStepBase + 532#64, u, g, heap, fs⟩ post := by
  obtain ⟨d, size⟩ : ∃ d, bs.length - n ≤ d := ⟨_, Nat.le_refl _⟩
  induction d generalizing n bound b cap xs S u g heap with
  | zero =>
    exact connect_part entry path old room enough fine state u14 failed more
      fun h _ _ _ _ _ _ _ _ low high => absurd high (by omega)
  | succ d loop =>
    exact connect_part entry path old room enough fine state u14 failed more
      fun h _ q g out S b cap xs low high enough state q14 => loop enough state q14 (by omega)

end BtcLean.Impl.ISA.X86.Chain
