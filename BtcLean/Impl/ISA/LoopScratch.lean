import BtcLean.Impl.ISA.LoopLanded

/-!
  # The stores of btcd's Step around the tokenizer call

  Step saves words in its own frame and in its argument slot, and then calls the
  tokenizer. This module does not depend on the architecture.

  Checked claims:
  * The stores of Step to its frame and to its argument slot keep the state of
    the loop.
  * Together with the changes of the tokenizer they are a stretch without a
    library call.
  * executeOpcode keeps the link and the other words in the frame of Step, also
    if it returns an error.
-/

namespace BtcLean.Impl.ISA.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (ExecState ScriptError Token)

variable {j : Job} {w : Turn} {k off n cost : Nat} {m mid heap out : Memory}
  {rs : List (Word × Nat)} {p : Permissions} {H : GoHeap} {a : StackArea} {g conds err : Word}
  {I : Word → Prop} {ctx : Script.Context} {pl : Place} {room : Nat} {st : ExecState} {t : Token}
  {res : Except ScriptError ExecState}

/-- Step's own stores keep the state between two opcodes. -/
theorem Primed.scratch (h : Primed j w m) (deep : k ≤ w.a.depth)
    (writes : Changes [(w.a.sp - word k, k), (w.a.sp + word 8, 8)] m heap) :
    GoFrame j.p j.H w.a w.g w.I heap heap ∧
      Holds j.p j.H w.a w.I j.ctx j.pl w.conds w.room w.st heap ∧
      TokenAt j.pl.vm j.pl.text j.ctx.script.length j.pl.cap w.pos heap ∧
      readLE heap (j.pl.vm + 208) 4 = readLE m (j.pl.vm + 208) 4 ∧ j.extra w.I heap := by
  have f := h.frame
  have top : 16 ≤ w.a.top := h.area.2
  have same : ∀ x, w.a.Off x → heap x = m x := fun x off => writes x fun r mem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact f.held.off_low off deep (Nat.le_add_right _ _)
    · exact f.held.off_high off (by omega)
  have own := h.holds.steps.2
  obtain ⟨token, count⟩ := h.token.1.kept (heap := heap) (fun x hit => by
    obtain ⟨o, lt, rfl⟩ := hit.offset
    exact same _ (own.off.2 o lt)) own.read.1
  exact ⟨area_frame f same, h.holds.area f same, token, count,
    j.steady _ _ _ _ h.extra fun x mem => ⟨mem, same x (f.off x mem)⟩⟩

/-- Step's own stores and the changes of the tokenizer. -/
theorem Primed.tokenized (h : Primed j w m) (deep : k ≤ w.a.depth)
    (writes : Changes ((w.a.sp - word k, k) :: nextWords w.a.sp j.pl.vm) m heap) :
    GoSpent j.H w.a.sp (nextWords w.a.sp j.pl.vm) 0 m heap := by
  have f := h.frame
  have top : 16 ≤ w.a.top := h.area.2
  have own := h.holds.steps.2
  refine .changed f writes deep le_rfl fun x mine r mem => ?_
  simp only [nextWords, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact f.held.off_high (f.held.records x mine) (by omega)
  · by_contra! inside
    have bad := (own.safe.2 _ (Nat.lt_of_lt_of_le inside (by decide : 88 ≤ 112))).user
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at bad
    exact bad mine

/-- The cells of the opcodes lie outside the stack area. -/
theorem Holds.cells_off (h : Holds p H a I ctx pl conds room st m) :
    ∀ x, ¬a.Off x → Outside (cells pl conds room ctx.sigVersion) x := by
  intro x near r mem
  by_contra! inside
  have far := (h.owned r mem).off.2 _ inside
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at far
  exact near far

/-- The words of the caller's frame, except for the argument slots of the
function that lies `k` bytes lower. -/
theorem spent_word (f : GoFrame p H a g I m m) (size : 48 ≤ k) (deep : k ≤ a.depth)
    (h : GoSpent H (a.sp - word k) (slots (a.sp - word k) :: rs) cost m heap)
    (clear : ∀ x, ¬a.Off x → Outside rs x) (place : off + n ≤ 8 ∨ 48 ≤ off)
    (high : off + n ≤ k + a.top) :
    readLE heap (a.sp - word k + word off) n = readLE m (a.sp - word k + word off) n := by
  rcases place with low | far
  swap
  · exact spent_frame f size deep h clear far high
  have floor := f.held.deep
  have base : (a.sp - word k).toNat = a.sp.toNat - k := StackArea.below_nat (by omega)
  have area : RV64.Span (H.Safe (a.sp - word k) m) (a.sp - word k) (k + a.top) :=
    (f.used.callee f.held (d := 0) (n := k + a.top) deep le_rfl).area
  refine h.read (area.field off n high) fun r mem i lt => ?_
  have := area.1
  rcases List.mem_cons.mp mem with rfl | mem
  · change 40 ≤ (a.sp - word k + word off + BitVec.ofNat 64 i - (a.sp - word k + word 8)).toNat
    rw [word, word, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  · refine clear _ ?_ r mem
    unfold StackArea.Off
    rw [BitVec.toNat_sub, StackArea.below_nat (by omega), BitVec.toNat_add, BitVec.toNat_add,
      base, word, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega

/-- The tokenizer call and a call that writes the words `rs` as a stretch of Step. -/
theorem spent_stretch (h : Primed (j.under k) w m) (large : 48 ≤ k)
    (first : GoSpent j.H w.a.sp (stepWords w.a.sp j.pl.vm) 0 m mid)
    (done : GoSpent j.H (w.a.sp - word k) (slots (w.a.sp - word k) :: rs) cost mid out) :
    GoSpent j.H w.a.sp (loopWords w.a.sp j.pl.vm ++ rs) cost m out := by
  have deep : j.need + k ≤ w.a.depth := h.area.1
  have top : 16 ≤ w.a.top := h.area.2
  obtain ⟨_, _, frame, _⟩ := h.holds.between h.frame top first
  have up : GoSpent j.H w.a.sp rs cost mid out := spent_up frame large (by omega) done
  refine ⟨?_, fun x safe away => ?_⟩
  · have := first.grown.trans up.grown
    rwa [Nat.zero_add] at this
  · obtain ⟨one, two⟩ := outside_loop away
    exact (up.kept x (safe.grown first.grown) two).trans (first.kept x safe one)

/-- The tokenizer call and executeOpcode as a stretch of Step, for every result. -/
theorem After.stretch (h : Primed (j.under k) w m) (large : 48 ≤ k)
    (first : GoSpent j.H w.a.sp (stepWords w.a.sp j.pl.vm) 0 m mid)
    (done : After j (w.fetched j k t) mid res err out) :
    GoSpent j.H w.a.sp (loopWords w.a.sp j.pl.vm ++ cells j.pl w.conds w.room j.ctx.sigVersion)
      (j.fee + j.hoard w.st.validationWeight w.room) m out := spent_stretch h large first done.spent

end BtcLean.Impl.ISA.Loop
