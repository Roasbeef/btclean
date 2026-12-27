import BtcLean.Impl.ISA.X86.Chain.Tip.UndoCall

/-!
  # `DisconnectTip` on x86-64 fills the record of a block

  Checked claims:
  * `leads_undoBlank`: the program writes an empty block into the new memory and calls the function
    that reads the block of the tip.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain hiding callStack CallReady TipHost UndoCalls UndoEntry TipRun
  TipState TipReady TipTurns TipDoes
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {C : TipRest H}
  {K : ChainPlace} {T : TipPlace} {fs d e s : Word} {c most n : Nat} {m0 m mid : Memory}
  {r u : Nat → Word} {g : Flags} {i : Stage} {V : ChainView} {R ts : List (Word × Nat)}
  {xs : List Word} {post : State → Prop}

private theorem zero_halves {m : Memory} {a : Word} (one : readLE m a 4 = 0#64)
    (two : readLE m (a + 4#64) 4 = 0#64) : readLE m a 8 = 0#64 := by
  have whole : readLE m a 8 = readLE m a 4 ||| readLE m (a + 4#64) 4 <<< 32 := by
    simp only [Btcd.RiscV.readLE, BitVec.add_assoc, BitVec.reduceAdd, Nat.reduceMul]
    bv_decide
  rw [whole, one, two]
  rfl

private theorem zero_three {m : Memory} {a : Word} (one : readLE m a 2 = 0#64)
    (two : readLE m (a + 2#64) 1 = 0#64) : readLE m a 3 = 0#64 := by
  have whole : readLE m a 3 = readLE m a 2 ||| readLE m (a + 2#64) 1 <<< 16 := by
    simp only [Btcd.RiscV.readLE, BitVec.add_assoc, BitVec.reduceAdd, Nat.reduceMul]
    bv_decide
  rw [whole, one, two]
  rfl

private theorem part_of (s : Word) :
    s + 20#64 ≠ s + 52#64 ∧ s + 52#64 ≠ s + 84#64 := by
  constructor <;> intro h <;> bv_decide

set_option maxRecDepth 65536 in
/-- The program fills the record of the block and calls `ReadBlockFromDisk`. -/
theorem leads_undoBlank (entry : UndoEntry p lib H C K T fs c most m0 r m i V R ts xs d e)
    (state : UndoState p lib H C K T fs r m i V R ts ts ⟨V.active, none, none, []⟩ V
      ((s, 128) :: undoParts r) n mid)
    (block : Owned (reads p) (writes p) 16 (s, 128)) (live : H.block mid s 128)
    (nonzero : s ≠ 0#64) (away : ∀ b ∈ undoParts r, Apart (s, 128) b)
    (u4 : u 4 = r 4 - 760#64) (u5 : u 5 = r 4 - 8#64) (u12 : u 12 = e) (u15 : u 15 = T.pool)
    (u0 : u 0 = s) (df : Forward u)
    (one : readLE mid (r 4 - 720#64) 8 = K.state) (two : readLE mid (r 4 - 736#64) 8 = T.verdict)
    (next : ∀ q g heap, q 4 = r 4 - 768#64 → q 7 = K.manager → q 6 = s + 16#64 → q 2 = e →
      UndoKept K r e s T.pool T.verdict q heap →
      readLE heap (r 4 - 768#64) 8 = coreAMD64DisconnectTipBase + 487#64 →
      UndoState p lib H C K T fs r m i V R ts ts ⟨V.active, none, none, []⟩ V
        ((s, 128) :: undoParts r) n heap →
      H.block heap s 128 → BlankBlock p s heap →
        Leads p lib ⟨2229008#64, q, g, heap, fs⟩ post) :
    Leads p lib ⟨coreAMD64DisconnectTipBase + 103#64, u, g, mid, fs⟩ post := by
  have ⟨differ, differ'⟩ := part_of s
  have act := entry.act
  have ⟨⟨shown, fixed⟩, value⟩ := entry.one
  have stack : Owned (reads p) (writes p) 16 (r 4 - 1048568#64, 1048568) := by
    have base : r 4 + 8#64 - BitVec.ofNat 64 1048576 = r 4 - 1048568#64 := by bv_decide
    have all := entry.ready.stack
    rwa [base] at all
  have shown : Shown (reads p) 8 (12406520#64, 8) := shown
  have ⟨saved, later⟩ := state.base entry.ready.later
  have ⟨tip, _⟩ := id state
  obtain ⟨V', R', calm, run⟩ := tip
  have mine := run.mine (b := (s, 128)) (by simp)
  have ⟨fields, _⟩ := entry.calls.files run.run.node
  have manager := run.run.node.chain.manager
  have fieldsStack : Apart (callStack 1048576 r) (K.state + 72#64, 32) :=
    entry.ready.node.chain.below.1
  have fieldsBlock : Apart (K.state + 72#64, 32) (s, 128) :=
    mine.2 _ (.tail _ (List.mem_append_left _ (.head _)))
  have gap : Apart (undoDeep r) (s, 128) := mine.2 _ (.head _)
  have low : Apart (undoLow r) (s, 128) := (away _ (by simp)).symm
  have keep := fixed_copy (p := user p) later fixed
  have counts : readLE mid 12406520#64 8 = 4294967297#64 := by x_fact
  have code' := (act.frozen later) .disconnectTip
  x_run code'
  rw [ite_eq_right differ.symm]
  x_run code'
  rw [ite_eq_right differ'.symm]
  x_run code'
  rw [ite_eq_right differ'.symm]
  x_run code'
  x_run code'
  refine leads_pause (known := fun fin => Changes [(s, 128), (r 4 - 728#64, 8), (r 4 - 768#64, 8)]
      mid fin ∧ BlankBlock p s fin ∧ readLE fin (r 4 - 728#64) 8 = s + 16#64 ∧
        readLE fin (r 4 - 768#64) 8 = 4224119#64)
    ⟨by region, ⟨by region, by x_fact, by x_fact, fun j lt => ?_,
      zero_three ?_ ?_⟩, by x_fact,
      by x_fact⟩ ?_
  · interval_cases j <;> refine zero_halves ?_ ?_ <;>
      simp only [BitVec.add_assoc, BitVec.reduceAdd, Nat.reduceMul, Nat.reduceAdd] <;>
      x_fact <;> rfl
  · x_fact
    rfl
  · simp only [BitVec.add_assoc, BitVec.reduceAdd]
    x_fact
    rfl
  clear code'
  rintro heap ⟨step, blank, body, back⟩
  have used : ∀ q ∈ [(s, 128), (r 4 - 728#64, 8), (r 4 - 768#64, 8)], H.Owned mid q.1 q.2 := by
    have whole := run.run.node.owned _ (.head _)
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨mine.1, used_part (state.1.owned (b := undoLow r) (by simp))
      (show Part (r 4 - 728#64, 8) (undoLow r) by region),
      used_part whole (show Part (r 4 - 768#64, 8) (undoDeep r) by region)⟩
  have since : Since H [] [(s, 128), (r 4 - 728#64, 8), (r 4 - 768#64, 8)] 0 mid heap :=
    .changes step used
  have same : Frozen (user p) mid heap := changes_frozen (p := user p) step (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by region, by region, by region⟩)
  have filled : UndoState p lib H C K T fs r m i V R ts ts ⟨V.active, none, none, []⟩ V
      ((s, 128) :: undoParts r) n heap := by
    have form : (s, 128) :: undoParts r = ((s, 128) :: undoParts r) ++ [] := by simp
    rw [form] at state ⊢
    refine state.aside (k := 0) since same ?_
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨.inr ⟨_, .head _, .refl⟩, .inr ⟨undoLow r, by simp, by region⟩, .inl (by region)⟩
  refine next _ _ heap (by x_fact) (by x_fact) (by x_fact) (by x_fact)
    ⟨by x_fact, by x_fact, by x_fact, by x_fact, by x_fact, by x_fact, body, by x_fact⟩
    back filled (since.blocks _ _ (Nat.succ_pos _) nonzero live fun _ mem => nomatch mem) blank

end BtcLean.Impl.ISA.X86.Chain
