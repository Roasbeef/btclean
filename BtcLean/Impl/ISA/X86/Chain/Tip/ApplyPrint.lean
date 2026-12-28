import BtcLean.Impl.ISA.X86.Chain.Tip.ApplyState

/-!
  # A call with arguments on the stack in Core's `ConnectTip` on x86-64

  The program pushes four arguments before it calls `LogPrintStr`. The stack of that function ends
  below them, and the four words are a range of the program during the call.

  Checked claims:
  * `TipRun.narrow`, `TipRun.widen`: a part of the stack of the callees becomes a range of the
    program, and becomes a part of the stack again.
  * `leads_applyPrint`: a call with a smaller stack below the pushed arguments.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain hiding callStack CallReady TipRun TipState TipReady TipTurns
  TipDoes
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {C : TipRest H}
  {B : List TipBlock → TipRest H} {K : ChainPlace} {T : TipPlace} {N : NodeRest H}
  {fits : List Word → Word → Prop} {lang fs x y d e code ret pc : Word}
  {c k z n : Nat} {m0 m mid heap : Memory} {r u : Nat → Word} {g : Flags} {i : Stage}
  {V V' W : ChainView} {R ts us own rest X rs : List (Word × Nat)} {f : TipPhase}
  {Q Q' a : Word × Nat} {post : State → Prop}

/-- The part `a` of the stack of the callees becomes a range of the program. The rest `Q'` stays
the stack. -/
theorem TipRun.narrow (h : TipRun p lib H N K fs r m Q rs i V R own n heap)
    (inner : Part Q' Q) (part : Part a Q) (apart : Apart a Q')
    (stack : Owned (reads p) (writes p) 16 Q') :
    TipRun p lib H N K fs r m Q' rs i V R (a :: own) n heap := by
  obtain ⟨saved, run, off, ⟨s, mem, deep⟩, _⟩ := h
  have whole := run.node.owned _ (.head _)
  have clear (b : Word × Nat) (mem : b ∈ nodeParts K V R) : Apart Q b := run.node.below b mem
  have split (q : Word × Nat) (mem : q ∈ topPart r :: a :: own) : q = a ∨ q ∈ topPart r :: own := by
    simp only [List.mem_cons] at mem ⊢
    tauto
  have run' : NodeRun (user p) H N K Q' rs m i V R [] (topPart r :: a :: own)
      (topPart r :: a :: own) n heap := by
    refine ⟨run.later, run.node.shift (used_part whole inner) fun b mem => (clear b mem).mono inner,
      fun q mem => absurd mem List.not_mem_nil, fun q mem => ?_,
      { run.moved with fresh := fun b mem x hit used => ?_ }⟩
    · rcases split q mem with rfl | mem
      · refine ⟨used_part whole part, List.forall_mem_cons.mpr ⟨apart.symm, fun t other => ?_⟩⟩
        exact ((clear t other).mono part).symm
      · have here := run.own q mem
        refine ⟨here.1, List.forall_mem_cons.mpr ⟨(here.2 Q (.head _)).mono inner,
          fun t other => here.2 t (.tail _ other)⟩⟩
    · rcases List.mem_append.mp mem with mem' | mem'
      · rcases split b mem' with rfl | mem'
        · exact ⟨s, ‹s ∈ rs›, deep x (part x hit)⟩
        · exact run.moved.fresh b (List.mem_append_left _ mem') x hit used
      · exact run.moved.fresh b (List.mem_append_right _ mem') x hit used
  have gaps := List.pairwise_cons.mp off
  refine ⟨saved, run', ?_, ⟨s, mem, fun x hit => deep x (inner x hit)⟩, stack⟩
  refine List.pairwise_cons.mpr ⟨List.forall_mem_cons.mpr ⟨?_, gaps.1⟩,
    List.pairwise_cons.mpr ⟨fun q other => ?_, gaps.2⟩⟩
  · exact (((run.own _ (.head _)).2 Q (.head _)).mono part).symm
  · exact ((run.own q (.tail _ other)).2 Q (.head _)).mono part

/-- The range `a` of the program becomes a part of the stack of the callees again. -/
theorem TipRun.widen (h : TipRun p lib H N K fs r m Q' rs i V R (a :: own) n heap)
    (cover : ∀ x, Hits Q x → Hits Q' x ∨ Hits a x) (deep : ∃ s ∈ rs, Part Q s)
    (stack : Owned (reads p) (writes p) 16 Q) :
    TipRun p lib H N K fs r m Q rs i V R own n heap := by
  obtain ⟨saved, run, off, _, _⟩ := h
  have here := run.own a (.tail _ (.head _))
  have whole : H.Owned heap Q.1 Q.2 := fun j lt => by
    rcases cover _ (hits_offset lt) with hit | hit
    · exact (run.node.owned _ (.head _)).hit hit
    · exact here.1.hit hit
  have clear (b : Word × Nat) (mem : b ∈ nodeParts K V R) : Apart Q b := fun x hit other =>
    (cover x hit).elim (fun hit => run.node.below b mem x hit other)
      fun hit => here.2 b (.tail _ mem) x other hit
  have gaps := List.pairwise_cons.mp off
  have gaps' := List.pairwise_cons.mp gaps.2
  have widen (q : Word × Nat) (mem : q ∈ topPart r :: own) : q ∈ topPart r :: a :: own := by
    simp only [List.mem_cons] at mem ⊢
    tauto
  have away (q : Word × Nat) (mem : q ∈ topPart r :: own) : Apart a q := by
    rcases List.mem_cons.mp mem with rfl | mem
    · exact (gaps.1 a (.head _)).symm
    · exact gaps'.1 q mem
  have run' : NodeRun (user p) H N K Q rs m i V R [] (topPart r :: own) (topPart r :: own) n
      heap := by
    refine ⟨run.later, run.node.shift whole clear, fun q mem => absurd mem List.not_mem_nil,
      fun q mem => ?_, { run.moved with fresh := fun b mem x hit used => ?_ }⟩
    · have mine := run.own q (widen q mem)
      refine ⟨mine.1, List.forall_mem_cons.mpr ⟨fun x hit other => ?_,
        fun t other => mine.2 t (.tail _ other)⟩⟩
      exact (cover x hit).elim (fun hit => mine.2 Q' (.head _) x hit other)
        fun hit => away q mem x hit other
    · exact run.moved.fresh b ((List.mem_append.mp mem).elim
        (fun mem => List.mem_append_left _ (widen b mem)) (List.mem_append_right _)) x hit used
  exact ⟨saved, run', List.pairwise_cons.mpr ⟨fun q mem => gaps.1 q (.tail _ mem), gaps'.2⟩, deep,
    stack⟩

/-- A call of a function that gets the ranges `X`, with four arguments on the stack below the
frame. -/
theorem leads_applyPrint {good : Memory → Prop}
    (entry : ApplyEntry p lib H C B K T fits lang fs c m0 r m k z V R ts x y d e)
    (state : ApplyState p lib H C K T fs r m V R ts i 1#64 code us f W (X ++ rest) n mid)
    (low : applyLow r ∈ rest) (u4 : u 4 = r 4 - 1520#64) (df : Forward u)
    (back : readLE mid (r 4 - 1520#64) 8 = ret) (link : Canonical ret)
    (enough : n + c ≤ applyRoom c z)
    (call : ∀ V' R', Calm K W V' → CallReady p H (C.at f) K m0 c 1044448 i V' R' X u mid →
      Performs p lib H (C.at f) K c 1044448 V' R' X pc u g mid fs fun _ i' V'' _ E heap =>
        i' = i ∧ Calm K V' V'' ∧ E = X ∧ good heap ∧ E.Pairwise Apart)
    (next : ∀ q g' heap, q 4 = r 4 - 1512#64 → Keeps saved q u → Forward q →
      ApplyState p lib H C K T fs r m V R ts i 1#64 code us f W (X ++ rest) (n + c) heap →
        good heap → RangesKept H rest mid heap →
          Leads p lib ⟨ret, q, g', heap, fs⟩ post) :
    Leads p lib ⟨pc, u, g, mid, fs⟩ post := by
  obtain ⟨⟨V', R', calm, run⟩, reason⟩ := state
  have below := apply_below entry
  have whole : Owned (reads p) (writes p) 16 (applyDeep r) := by region
  have narrow := run.narrow (a := (r 4 - 1512#64, 32)) (Q' := (r 4 - 1045960#64, 1044448))
    (by region) (by region) (by region) (by region)
  have form : (r 4 - 1512#64, 32) :: ((X ++ rest) ++ verdictParts T.verdict us) =
      [(r 4 - 1512#64, 32)] ++ (X ++ (rest ++ verdictParts T.verdict us)) := by simp
  rw [form] at narrow
  have shape : callStack 1044448 u = (r 4 - 1045960#64, 1044448) := by
    rw [callStack, u4, Prod.mk.injEq]
    exact ⟨by bv_decide, rfl⟩
  have base : u 4 + 8#64 - BitVec.ofNat 64 1044448 = r 4 - 1045960#64 := by
    rw [u4]
    bv_decide
  have at_ : readLE mid (u 4) 8 = ret := by rw [u4]; exact back
  have ready := narrow.ready (s := 1044448) shape (at_ ▸ link) (by rw [u4]; region) df
    (by
      rw [base]
      change Owned (reads p) (writes p) 16 (r 4 - 1045960#64, 1044440)
      region)
    (room_less entry.ready.room enough)
  refine leads_handed (call V' R' calm { ready with later := entry.ready.later.trans ready.later })
    narrow.saved.1.keep
    fun q g' heap q4 saves forward _ ⟨i', V'', R'', E, step⟩ same => ?_
  obtain ⟨stage, calm', lent, result, apart⟩ := step.out
  subst i' E
  obtain ⟨run', _⟩ := narrow.call step same shape apart
  have settled := narrow.called step shape
  have wide := run'.widen (Q := applyDeep r) (fun x hit => by
    by_cases inside : Hits (r 4 - 1045960#64, 1044448) x
    · exact .inl inside
    · refine .inr ?_
      have split : x - (r 4 - 1512#64) = x - (r 4 - 1045960#64) - 1044448#64 := by bv_decide
      change (x - (r 4 - 1045960#64)).toNat < 1044480 at hit
      change ¬(x - (r 4 - 1045960#64)).toNat < 1044448 at inside
      change (x - (r 4 - 1512#64)).toNat < 32
      rw [split, BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
        rw [show (1044448#64).toNat = 1044448 by rfl]
        omega)), show (1044448#64).toNat = 1044448 by rfl]
      omega) run.deep whole
  rw [at_]
  refine next q g' heap (by rw [q4, u4]; bv_decide) saves forward
    ⟨⟨V'', R'', calm.trans calm', by rw [List.append_assoc X rest]; exact wide⟩,
      reason.settled (settled.mono fun q mem => by simp [mem])⟩ result
    (settled.mono fun q mem => by simp [mem])

end BtcLean.Impl.ISA.X86.Chain
