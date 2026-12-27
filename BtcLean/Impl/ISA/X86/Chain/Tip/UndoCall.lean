import BtcLean.Impl.ISA.X86.Chain.Tip.UndoState

/-!
  # The calls of `DisconnectTip` on x86-64

  Checked claims:
  * `UndoKept.copied`: a call keeps the registers and the variables of the program.
  * `leads_undoCall`, `leads_undoBare`: a call of a function of the node in the state of
    `DisconnectTip`, with and without a range of the program.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain hiding callStack CallReady TipHost UndoCalls UndoEntry TipRun
  TipState TipReady TipTurns TipDoes
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {C : TipRest H}
  {K : ChainPlace} {T : TipPlace} {fs d e s v w pc ret : Word} {c most n : Nat}
  {m0 m mid heap : Memory} {r u q : Nat → Word} {g : Flags} {i : Stage} {V W : ChainView}
  {R ts us own as X bs : List (Word × Nat)} {xs : List Word} {f f' : TipPhase}
  {post : State → Prop} {out : TipPhase → TipClaim} {good : (Nat → Word) → Prop}

/-- What stays the same across the calls of the program: the registers of the frame, the tip `e`,
the block `s` and the variables. The program uses the register 15 for `v` and the variable of the
second argument for `w`. These are first the pool for disconnected blocks and the verdict. -/
structure UndoKept (K : ChainPlace) (r : Nat → Word) (e s v w : Word) (u : Nat → Word)
    (heap : Memory) : Prop where
  /-- The frame pointer. -/
  frame : u 5 = r 4 - 8#64
  /-- The tip. -/
  tip : u 12 = e
  /-- The block. -/
  block : u 3 = s
  /-- The register 15. -/
  other : u 15 = v
  /-- The direction flag. -/
  forward : Forward u
  /-- The `Chainstate`. -/
  state : readLE heap (r 4 - 720#64) 8 = K.state
  /-- The address of the transactions of the block. -/
  body : readLE heap (r 4 - 728#64) 8 = s + 16#64
  /-- The last variable. -/
  slot : readLE heap (r 4 - 736#64) 8 = w

/-- The variables survive a step that keeps them. -/
theorem UndoKept.copied (h : UndoKept K r e s v w u mid) (saves : Keeps saved q u)
    (df : Forward q) (copy : Copy mid heap (r 4 - 760#64) (r 4 - 760#64) 64) :
    UndoKept K r e s v w q heap := by
  obtain ⟨u5, u12, u3, u15, _, one, two, three⟩ := h
  exact ⟨by x_fact, by x_fact, by x_fact, by x_fact, df, by x_fact, by x_fact, by x_fact⟩

/-- Other registers with the same values in the registers of `UndoKept`. -/
theorem UndoKept.moved (h : UndoKept K r e s v w u mid) (same : Keeps [3, 5, 12, 15, 48] q u) :
    UndoKept K r e s v w q mid := by
  obtain ⟨u5, u12, u3, u15, df, one, two, three⟩ := h
  exact ⟨by x_fact, by x_fact, by x_fact, by x_fact, by x_fact, one, two, three⟩

/-- The two other saved registers of the program have the same values. -/
def UndoMore (q u : Nat → Word) : Prop := q 13 = u 13 ∧ q 14 = u 14

/-- A call keeps them. -/
theorem UndoMore.of (saves : Keeps saved q u) : UndoMore q u :=
  ⟨by x_fact, by x_fact⟩

/-- The stack of a callee. -/
theorem undo_stack (u4 : u 4 = r 4 - 768#64) : callStack 1044480 u = undoDeep r := by
  rw [callStack, u4, undoDeep, Prod.mk.injEq]
  exact ⟨by bv_decide, rfl⟩

/-- The stack below the frame, from the base of the stack of the function. -/
theorem undo_below (entry : UndoEntry p lib H C K T fs c most m0 r m i V R ts xs d e) :
    Owned (reads p) (writes p) 16 (r 4 - 1048568#64, 1047808) := by
  have base : r 4 + 8#64 - BitVec.ofNat 64 1048576 = r 4 - 1048568#64 := by bv_decide
  have all := entry.ready.stack
  rw [base] at all
  change Owned (reads p) (writes p) 16 (r 4 - 1048568#64, 1048568) at all
  region

/-- The return address of a callee and its stack. -/
theorem undo_callee (entry : UndoEntry p lib H C K T fs c most m0 r m i V R ts xs d e)
    (u4 : u 4 = r 4 - 768#64) :
    Shown (reads p) 8 (u 4, 8) ∧
      Owned (reads p) (writes p) 16 (u 4 + 8#64 - BitVec.ofNat 64 1044480, 1044480 - 8) := by
  have below := undo_below entry
  have base : u 4 + 8#64 - BitVec.ofNat 64 1044480 = r 4 - 1045240#64 := by
    rw [u4]
    bv_decide
  rw [base, u4]
  change _ ∧ Owned (reads p) (writes p) 16 (r 4 - 1045240#64, 1044472)
  exact ⟨by region, by region⟩

private theorem returned (x : Word) : x - 768#64 + 8#64 = x - 760#64 := by bv_decide

/-- The address of a return address that the program pushes. -/
theorem undo_pushed (x : Word) : x + 18446744073709550848#64 = x - 768#64 := by bv_decide

/-- A call pushes its return address `x` on the stack. -/
theorem leads_undoPush {a x : Word} {z : Nat → Word}
    (entry : UndoEntry p lib H C K T fs c most m0 r m i V R ts xs d e)
    (state : UndoState p lib H C K T fs r m i V R ts us f W own n mid)
    (kept : UndoKept K r e s v w z mid) (same : Keeps [3, 5, 12, 15, 48] u z)
    (at_ : a = r 4 + 18446744073709550848#64)
    (next : ∀ heap, UndoState p lib H C K T fs r m i V R ts us f W own n heap →
      UndoKept K r e s v w u heap → readLE heap (r 4 - 768#64) 8 = x → RangesKept H own mid heap →
        Leads p lib ⟨pc, u, g, heap, fs⟩ post) :
    Leads p lib ⟨pc, u, g, Btcd.RiscV.storeLE 8 mid a x, fs⟩ post := by
  rw [at_, undo_pushed]
  have stack := undo_below entry
  obtain ⟨heap, out⟩ : ∃ heap, heap = Btcd.RiscV.storeLE 8 mid (r 4 - 768#64) x := ⟨_, rfl⟩
  rw [← out]
  have step : Changes [(r 4 - 768#64, 8)] mid heap := by
    rw [out]
    exact changes_store (fun _ _ => rfl) (by region) (.head _) _
  have low : Part (r 4 - 768#64, 8) (undoDeep r) := by region
  have pushed : UndoState p lib H C K T fs r m i V R ts us f W ([] ++ own) n heap := by
    have ⟨_, _, _, run⟩ := state.1
    refine (show UndoState p lib H C K T fs r m i V R ts us f W ([] ++ own) n mid from state)
      |>.aside (k := 0) (.changes step (List.forall_mem_singleton.mpr
        (used_part (run.run.node.owned _ (.head _)) low)))
        (changes_frozen (p := user p) step (List.forall_mem_singleton.mpr
          (show RV64.Span (writes p) (r 4 - 768#64) 8 by region)))
        (List.forall_mem_singleton.mpr (.inl low))
  have moved := kept.moved same
  refine next heap pushed
    ⟨moved.frame, moved.tip, moved.block, moved.other, moved.forward, ?_, ?_, ?_⟩
    (by rw [out]; x_fact) ?_
  · have := kept.state
    rw [out]
    x_fact
  · have := kept.body
    rw [out]
    x_fact
  · have := kept.slot
    rw [out]
    x_fact
  · obtain ⟨_, _, _, run⟩ := state.1
    have mine (b : Word × Nat) (mem : b ∈ own) :=
      run.mine (b := b) (List.mem_append_left _ mem)
    exact Since.settled (gone := []) (.changes step (List.forall_mem_singleton.mpr
      (used_part (run.run.node.owned _ (.head _)) low))) (by simp) (fun b mem => (mine b mem).1)
      fun b mem t other => by
        obtain rfl := List.mem_singleton.mp other
        exact ((mine b mem).2 _ (.head _)).mono low

/-- The program calls a function and lends it the ranges `X`. -/
theorem leads_undoCall (entry : UndoEntry p lib H C K T fs c most m0 r m i V R ts xs d e)
    (state : UndoState p lib H C K T fs r m i V R ts us f W (as ++ (X ++ bs)) n mid)
    (kept : UndoKept K r e s v w u mid) (low : undoLow r ∈ as ++ bs)
    (u4 : u 4 = r 4 - 768#64) (back : readLE mid (r 4 - 768#64) 8 = ret) (link : Canonical ret)
    (enough : n + c ≤ undoRoom c most)
    (call : ∀ V' R', Calm K W V' → TipReady p H C K m0 c f i V' R' X u mid →
      TipTurns p lib H C K c i V' R' X pc u g mid fs out)
    (off : ∀ f' q E heap, out f' q E heap → E.Pairwise Apart)
    (next : ∀ f' q g' E heap, q 4 = r 4 - 760#64 → UndoKept K r e s v w q heap → UndoMore q u →
      UndoState p lib H C K T fs r m i V R ts us f' W (as ++ (E ++ bs)) (n + c) heap →
        out f' q E heap → RangesKept H (as ++ bs) mid heap →
          Leads p lib ⟨ret, q, g', heap, fs⟩ post) :
    Leads p lib ⟨pc, u, g, mid, fs⟩ post := by
  obtain ⟨tip, reason⟩ := state
  have form : (as ++ (X ++ bs)) ++ verdictParts T.verdict us =
      as ++ (X ++ (bs ++ verdictParts T.verdict us)) := by simp
  rw [form] at tip
  have at_ : readLE mid (u 4) 8 = ret := by rw [u4]; exact back
  have ⟨top, deep⟩ := undo_callee entry u4
  refine leads_tipCall tip entry.ready.later (undo_stack u4) (at_ ▸ link) top kept.forward
    deep entry.ready.room enough call off
    fun f' q g' E heap q4 saves df state result settled _ => ?_
  have form : (as ++ (E ++ bs)) ++ verdictParts T.verdict us =
      as ++ (E ++ (bs ++ verdictParts T.verdict us)) := by simp
  rw [← form] at state
  have q4' : q 4 = r 4 - 760#64 := by rw [q4, u4, returned]
  have used : RangesKept H (as ++ bs) mid heap := settled.mono fun q mem => by
    simp only [List.mem_cons, List.mem_append] at mem ⊢
    tauto
  rw [at_]
  exact next f' q g' E heap q4' (kept.copied saves df (used.copies _ low)) (.of saves)
    ⟨state, reason.settled (settled.mono fun q mem => by simp [mem])⟩ result used

/-- The program calls a function that gets no range of the program. -/
theorem leads_undoBare (entry : UndoEntry p lib H C K T fs c most m0 r m i V R ts xs d e)
    (state : UndoState p lib H C K T fs r m i V R ts us f W own n mid)
    (kept : UndoKept K r e s v w u mid) (low : undoLow r ∈ own)
    (u4 : u 4 = r 4 - 768#64) (back : readLE mid (r 4 - 768#64) 8 = ret) (link : Canonical ret)
    (enough : n + c ≤ undoRoom c most)
    (call : ∀ V' R', Calm K W V' → TipReady p H C K m0 c f i V' R' [] u mid →
      TipDoes p lib H C K c f' i V' R' [] pc u g mid fs (Again [] good))
    (next : ∀ q g' heap, q 4 = r 4 - 760#64 → UndoKept K r e s v w q heap → UndoMore q u →
      UndoState p lib H C K T fs r m i V R ts us f' W own (n + c) heap → good q →
        RangesKept H own mid heap →
          Leads p lib ⟨ret, q, g', heap, fs⟩ post) :
    Leads p lib ⟨pc, u, g, mid, fs⟩ post := by
  have at_ : readLE mid (u 4) 8 = ret := by rw [u4]; exact back
  have ⟨top, deep⟩ := undo_callee entry u4
  refine leads_tipBare state.1 entry.ready.later (undo_stack u4) (at_ ▸ link) top kept.forward
    deep entry.ready.room enough call fun q g' heap q4 saves df next' result settled _ => ?_
  have q4' : q 4 = r 4 - 760#64 := by rw [q4, u4, returned]
  have used : RangesKept H own mid heap :=
    settled.mono fun q mem => .tail _ (List.mem_append_left _ mem)
  rw [at_]
  exact next q g' heap q4' (kept.copied saves df (used.copies _ low)) (.of saves)
    ⟨next', state.2.settled (settled.mono fun q mem => .tail _ (List.mem_append_right _ mem))⟩
    result used

end BtcLean.Impl.ISA.X86.Chain
