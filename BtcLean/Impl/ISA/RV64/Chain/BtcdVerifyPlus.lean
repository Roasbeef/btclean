import BtcLean.Impl.ISA.RV64.Chain.AttachStop
import BtcLean.Impl.ISA.RV64.Chain.AttachTurn
import BtcLean.Impl.ISA.RV64.Chain.BtcdVerifyAppend
import BtcLean.Impl.ISA.RV64.Chain.BtcdVerifyAttach
import BtcLean.Impl.ISA.RV64.Chain.BtcdVerifyJudge

/-!
  # btcd's verifyReorganizationValidity walks over the blocks to attach

  Checked claims:
  * `Passing.push`: one more block passes.
  * `leads_verifyAttachStep`: one iteration of the loop.
  * `leads_attachLoop`: the loop ends at the end of the list, or at the first block that the
    function checkConnectBlock refuses.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {V : IndexView} {C : CoinView} {S : Given} {H : HoldSite} {J : VerifyPlace}
  {n : List (Word × Nat)} {s s' : BestStore} {t v p g : Word} {l : List BlockHeader}
  {W : Word → Word} {c c' : CoinState} {depth e k T N : Nat} {q : Nat → Word} {m : Memory}
  {B : BtcLean.Block} {ds xs F : List BtcLean.Block}

/-- The cost for one block to attach. The set has at most `N` changed nodes. -/
def attachCost (G : Program) (V : IndexView) (C : CoinView) (T N : Nat) : Nat :=
  3 * C.cost T + 2 * G.fee + V.total N

/-- The function checkConnectBlock accepts the first `k` blocks of `xs`, one after the other,
on top of the blocks `F`. -/
def Passing (C : CoinView) (xs F : List BtcLean.Block) (k : Nat) : Prop :=
  ∀ (j : Nat) (B : BtcLean.Block), j < k → xs[j]? = some B →
    C.accepts (C.after ((xs.take j).reverse ++ F)) B

/-- One more block passes. -/
theorem Passing.push (h : Passing C xs F k) (at_ : xs[k]? = some B)
    (yes : C.accepts (C.after ((xs.take k).reverse ++ F)) B) : Passing C xs F (k + 1) := by
  intro j B' low at'
  rcases Nat.lt_succ_iff_lt_or_eq.mp low with less | rfl
  · exact h j B' less at'
  · obtain rfl : B = B' := Option.some.inj (at_.symm.trans at')
    exact yes

/-- One iteration loads a block and checks it, if it is not known to be valid. -/
theorem leads_verifyAttachStep (rt : Runtime G) (lib : IndexLibrary G V)
    (coins : CoinLibrary G V C H.b) (undo : UndoLibrary G V C H.b g) (types : SwitchTypes S)
    (jumps : Linked G.p BtcdJumpsRV64.image m) (parts : Linked G.p VerifyPart.image m)
    (code : Linked G.p C.code m) (locks : Linked G.p BtcdLockRV64.image m)
    (states : Linked G.p BtcdIndexRV64.image m) (deep : G.deep + 512 ≤ depth)
    (deep' : C.deep ≤ depth) (site : VerifySite G S H g J)
    (turn : AttachTurn G V C S H J n s t l W c p ds xs F depth k s' c' e q m)
    (head : AttachHead J k q) (here : J.ws[k]? = some v) (at_ : xs[k]? = some B)
    (block : SwitchBlock G C S c.stored v B ((xs.take k).reverse ++ F))
    (start : B.header.hash ≠ C.params.genesis.header.hash) (settled : c.ahead = none)
    (known : (v + 112#64, 1) ∈ s.status) (nodup : J.ws.Nodup)
    (valid : W v &&& 2#64 ≠ 0#64 → C.accepts (C.after ((xs.take k).reverse ++ F)) B ∧
      C.exist (C.after ((xs.take k).reverse ++ F)) B)
    (size : s.dirty.card + J.ws.length ≤ N) (fits : c.count + switchCount xs ≤ T)
    (cheap : attachCost G V C T N ≤ e) :
    Leads G.p G.lib ⟨0x2e08ae#64, q, m⟩ fun o =>
      (o.pc = 0x2e08ae#64 ∧ AttachHead J (k + 1) o.regs ∧
        C.accepts (C.after ((xs.take k).reverse ++ F)) B ∧ ∃ s' c', AttachTurn G V C S H J n s t l
          W c p ds xs F depth (k + 1) s' c' (e - attachCost G V C T N) o.regs o.mem) ∨
      o.pc = 0x2e0a6e#64 ∧ ¬C.accepts (C.after ((xs.take k).reverse ++ F)) B ∧
        ∃ x w s' c', AttachStop G V C S H J n s t l W c p xs depth k v x w s' c'
          (e - attachCost G V C T N) o.regs o.mem := by
  unfold attachCost at cheap ⊢
  obtain ⟨run, more, moved, few, count, view, slots, loop, old, new⟩ := turn
  have lt : k < J.ws.length := (List.getElem?_eq_some_iff.mp here).1
  have total := switchCount_take at_
  have most := switchCount_le (xs := xs) (k := k + 1)
  have out := fresh_take nodup here
  have next : J.ws.take (k + 1) = J.ws.take k ++ [v] := by
    rw [List.take_add_one, here, Option.toList_some]
  have mono := lib.mono (show s'.dirty.card ≤ N by omega)
  refine ((leads_verifyAttach rt lib coins undo types jumps parts code deep deep' site slots loop
    run here (more.stored ▸ block) head (T := T) (by omega) (by omega)).frozen G.keep).bind ?_
  clear run slots loop head
  rintro ⟨at₁, q₁, heap₁⟩ ⟨⟨here₁, x, w, cs₁, j₁, le₁, run, slots, loop, line, cells, own₄, one₁,
    two₁, three₁⟩, frozen⟩
  dsimp only at here₁ run slots loop line cells one₁ two₁ three₁ frozen
  rv_transport frozen
  subst here₁
  refine ((leads_verifyAppend rt lib coins jumps parts states deep site slots loop line cells own₄
    run lt (moved.status ▸ known)).frozen G.keep).bind ?_
  clear run slots loop line cells
  rintro ⟨at₂, q₂, heap₂⟩ ⟨⟨here₂, status, run, slots, loop, line, cells, one₂, two₂, three₂,
    value⟩, frozen⟩
  dsimp only at here₂ status run slots loop line cells one₂ two₂ three₂ value frozen
  rv_transport frozen
  subst here₂
  have same : raise W (J.ws.take k) 2#64 v = W v := raise_out out
  have rows₁ := old.same le_rfl (same_trans one₁ one₂) (same_trans two₁ two₂)
    (fun _ _ _ one => one) (fun _ _ one => one)
  have rows₂ := (new.same (c' := { c' with
    blocks := fun y B' n' => c'.blocks y B' n' ∨ y = w ∧ B' = B ∧
      n' = ((xs.take k).reverse ++ F).length + 1
    count := j₁ }) lt.le three₁ fun _ _ _ one => .inl one).push lt site.few' at_ three₂ value
      (fun _ _ _ one => one) (.inr ⟨rfl, rfl, rfl⟩)
  by_cases bit : W v &&& 2#64 = 0#64
  · by_cases yes : C.accepts (C.after ((xs.take k).reverse ++ F)) B
    · refine (leads_verifyCheck (T := T) lib coins jumps parts code locks states deep deep' site
        slots loop line cells own₄ run here (moved.status ▸ known) (more.stored ▸ block) start
        (.inr ⟨rfl, rfl, rfl⟩) (more.ahead.trans settled) view status (same ▸ bit) yes
        (by dsimp only; omega) (by dsimp only; omega)).mono ?_
      rintro ⟨at₃, q₃, heap₃⟩ ⟨here₃, head, cs₃, hs, j₃, le₃, run, slots, loop, one₃, two₃, three₃⟩
      dsimp only at here₃ head run slots loop one₃ two₃ three₃ le₃
      rw [raise_push out, ← next] at run
      refine .inl ⟨here₃, head, yes, _, _, ⟨run.less (.refl _) (fun r mem => ⟨r, mem, .refl⟩) ?_,
        more.trans ⟨rfl, rfl, rfl, fun _ _ _ one => .inl one, fun _ _ one => one⟩,
        moved.trans ⟨rfl, rfl, rfl⟩, ?_, ?_, ?_, slots, loop, rows₁.same le_rfl one₃ two₃
          (fun _ _ _ one => .inl one) (fun _ _ one => one), rows₂.same lt three₃
            fun _ _ _ one => one⟩⟩
      · omega
      · have := Finset.card_insert_le v s'.dirty
        dsimp only
        omega
      · dsimp only
        omega
      · rw [take_reverse at_]
    · refine (leads_verifyRefuse (T := T) lib coins parts code deep' site slots cells own₄ run
        (more.stored ▸ block) start (.inr ⟨rfl, rfl, rfl⟩) (more.ahead.trans settled) view status
        (same ▸ bit) yes (by dsimp only; omega) (by omega)).mono ?_
      rintro ⟨at₃, q₃, heap₃⟩ ⟨here₃, error, cs₃, j₃, le₃, run, slots, cells⟩
      dsimp only at here₃ error run slots cells le₃
      refine .inr ⟨here₃, yes, x, w, _, _, ⟨run.less (.refl _) (fun r mem => ⟨r, mem, .refl⟩) ?_,
        more.trans ⟨rfl, rfl, rfl, fun _ _ _ one => .inl one, fun _ _ one => one⟩,
        moved.trans ⟨rfl, rfl, rfl⟩, few, ?_, ⟨rfl, rfl⟩, slots, cells, error⟩⟩
      · omega
      · dsimp only
        omega
  · obtain ⟨yes, exist⟩ := valid bit
    refine (leads_verifyKnown (T := T) lib coins undo jumps parts code deep' site slots loop line
      cells own₄ run here (more.stored ▸ block) (.inr ⟨rfl, rfl, rfl⟩) (more.ahead.trans settled)
      view status (same ▸ bit) exist (by dsimp only; omega) (by omega)).mono ?_
    rintro ⟨at₃, q₃, heap₃⟩ ⟨here₃, head, cs₃, j₃, le₃, run, slots, loop, one₃, two₃, three₃⟩
    dsimp only at here₃ head run slots loop one₃ two₃ three₃ le₃
    have byte : (W v).toNat < 256 := by
      have value := run.index.status v (moved.status ▸ known)
      rw [same] at value
      rw [← value, readLE_toNat _ _ (by decide)]
      exact number_lt _ _ 1
    rw [raise_known out (or_valid bit byte), ← next] at run
    refine .inl ⟨here₃, head, yes, _, _, ⟨run.less (.refl _) (fun r mem => ⟨r, mem, .refl⟩) ?_,
      more.trans ⟨rfl, rfl, rfl, fun _ _ _ one => .inl one, fun _ _ one => one⟩,
      moved.trans ⟨rfl, rfl, rfl⟩, ?_, ?_, ?_, slots, loop, rows₁.same le_rfl one₃ two₃
        (fun _ _ _ one => .inl one) (fun _ _ one => one), rows₂.same lt three₃
          fun _ _ _ one => one⟩⟩
    · omega
    · dsimp only
      omega
    · dsimp only
      omega
    · rw [take_reverse at_]

/-- The loop, from any of its iterations. -/
private theorem leads_attachFrom (rt : Runtime G) (lib : IndexLibrary G V)
    (coins : CoinLibrary G V C H.b) (undo : UndoLibrary G V C H.b g) (types : SwitchTypes S)
    (deep : G.deep + 512 ≤ depth) (deep' : C.deep ≤ depth) (site : VerifySite G S H g J)
    (up : Upward G C S c.stored J.ws xs F)
    (start : ∀ B ∈ xs, B.header.hash ≠ C.params.genesis.header.hash) (settled : c.ahead = none)
    (known : ∀ v ∈ J.ws, (v + 112#64, 1) ∈ s.status)
    (valid : ∀ (j : Nat) (v : Word) (B : BtcLean.Block), J.ws[j]? = some v → xs[j]? = some B →
      W v &&& 2#64 ≠ 0#64 → C.accepts (C.after ((xs.take j).reverse ++ F)) B ∧
        C.exist (C.after ((xs.take j).reverse ++ F)) B)
    (size : s.dirty.card + J.ws.length ≤ N) (fits : c.count + switchCount xs ≤ T) (left : Nat) :
    ∀ (k : Nat) (s' : BestStore) (c' : CoinState) (e : Nat) (q : Nat → Word) (m : Memory),
      left + k = J.ws.length → Linked G.p BtcdJumpsRV64.image m →
      Linked G.p VerifyPart.image m → Linked G.p C.code m → Linked G.p BtcdLockRV64.image m →
      Linked G.p BtcdIndexRV64.image m →
      AttachTurn G V C S H J n s t l W c p ds xs F depth k s' c' e q m → AttachHead J k q →
      Passing C xs F k → left * attachCost G V C T N ≤ e →
      Leads G.p G.lib ⟨0x2e08ae#64, q, m⟩ fun o =>
        (o.pc = 0x2e08ae#64 ∧ AttachHead J J.ws.length o.regs ∧ Passing C xs F J.ws.length ∧
          ∃ s' c', AttachTurn G V C S H J n s t l W c p ds xs F depth J.ws.length s' c'
            (e - left * attachCost G V C T N) o.regs o.mem) ∨
        o.pc = 0x2e0a6e#64 ∧ ∃ j v B, k ≤ j ∧ J.ws[j]? = some v ∧ xs[j]? = some B ∧
          Passing C xs F j ∧ ¬C.accepts (C.after ((xs.take j).reverse ++ F)) B ∧ ∃ x w s' c' e',
            e ≤ e' + (j + 1 - k) * attachCost G V C T N ∧
              AttachStop G V C S H J n s t l W c p xs depth j v x w s' c' e' o.regs o.mem := by
  induction left with
  | zero =>
    intro k s' c' e q m eq _ _ _ _ _ turn head yes _
    obtain rfl : k = J.ws.length := by omega
    rw [Nat.zero_mul, Nat.sub_zero]
    exact .done (.inl ⟨rfl, head, yes, s', c', turn⟩)
  | succ left ih =>
    intro k s' c' e q m eq jumps parts code locks states turn head yes cheap
    have lt : k < J.ws.length := by omega
    have lt' : k < xs.length := up.1 ▸ lt
    have here : J.ws[k]? = some J.ws[k] := List.getElem?_eq_getElem lt
    have at_ : xs[k]? = some xs[k] := List.getElem?_eq_getElem lt'
    rw [Nat.succ_mul] at cheap ⊢
    refine ((leads_verifyAttachStep rt lib coins undo types jumps parts code locks states deep deep'
      site turn head here at_ (up.2 k _ _ here at_) (start _ (List.getElem_mem lt')) settled
      (known _ (List.getElem_mem lt)) up.nodup (valid k _ _ here at_) size fits
      (by omega)).frozen G.keep).bind ?_
    clear turn head
    rintro ⟨at₁, q₁, heap₁⟩ ⟨⟨here₁, head, pass, s₁, c₁, turn⟩ |
      ⟨here₁, fail, x, w, s₁, c₁, stop⟩, frozen⟩
    · dsimp only at here₁ head turn frozen
      rv_transport frozen
      subst here₁
      refine (ih (k + 1) s₁ c₁ _ q₁ heap₁ (by omega) jumps parts code locks states turn head
        (yes.push at_ pass) (by omega)).mono ?_
      rintro o (⟨here, head, pass, s₂, c₂, turn⟩ |
        ⟨here, j, v, B, low, one, two, pass, fail, x, w, s₂, c₂, e', le, stop⟩)
      · refine .inl ⟨here, head, pass, s₂, c₂, ?_⟩
        rwa [Nat.sub_sub, Nat.add_comm (attachCost G V C T N)] at turn
      · refine .inr ⟨here, j, v, B, by omega, one, two, pass, fail, x, w, s₂, c₂, e', ?_, stop⟩
        rw [show j + 1 - k = (j + 1 - (k + 1)) + 1 by omega, Nat.succ_mul]
        omega
    · dsimp only at here₁ stop
      refine .done (.inr ⟨here₁, k, _, _, le_rfl, here, at_, yes, fail, x, w, s₁, c₁, _, ?_,
        stop⟩)
      rw [Nat.add_sub_cancel_left, Nat.one_mul]
      omega

/-- The loop ends at the end of the list, or at the first block that the function
checkConnectBlock refuses. -/
theorem leads_attachLoop (rt : Runtime G) (lib : IndexLibrary G V)
    (coins : CoinLibrary G V C H.b) (undo : UndoLibrary G V C H.b g) (types : SwitchTypes S)
    (jumps : Linked G.p BtcdJumpsRV64.image m) (parts : Linked G.p VerifyPart.image m)
    (code : Linked G.p C.code m) (locks : Linked G.p BtcdLockRV64.image m)
    (states : Linked G.p BtcdIndexRV64.image m) (deep : G.deep + 512 ≤ depth)
    (deep' : C.deep ≤ depth) (site : VerifySite G S H g J)
    (up : Upward G C S c.stored J.ws xs F)
    (start : ∀ B ∈ xs, B.header.hash ≠ C.params.genesis.header.hash) (settled : c.ahead = none)
    (known : ∀ v ∈ J.ws, (v + 112#64, 1) ∈ s.status)
    (valid : ∀ (j : Nat) (v : Word) (B : BtcLean.Block), J.ws[j]? = some v → xs[j]? = some B →
      W v &&& 2#64 ≠ 0#64 → C.accepts (C.after ((xs.take j).reverse ++ F)) B ∧
        C.exist (C.after ((xs.take j).reverse ++ F)) B)
    (size : s.dirty.card + J.ws.length ≤ N) (fits : c.count + switchCount xs ≤ T)
    (view : c.view = some (p, F)) (slots : VerifySlots H.sp H.b p J m)
    (loop : DetachSlots H.sp J J.vs.length m) (old : DetachRows J ds F c m J.vs.length)
    (run : HoldRun G V C S H (verifyFrame H.sp J) n s t l W c depth e q m) (head : AttachHead J 0 q)
    (cheap : J.ws.length * attachCost G V C T N ≤ e) :
    Leads G.p G.lib ⟨0x2e08ae#64, q, m⟩ fun o =>
      (o.pc = 0x2e08ae#64 ∧ AttachHead J J.ws.length o.regs ∧ Passing C xs F J.ws.length ∧
        ∃ s' c', AttachTurn G V C S H J n s t l W c p ds xs F depth J.ws.length s' c'
          (e - J.ws.length * attachCost G V C T N) o.regs o.mem) ∨
      o.pc = 0x2e0a6e#64 ∧ ∃ j v B, J.ws[j]? = some v ∧ xs[j]? = some B ∧ Passing C xs F j ∧
        ¬C.accepts (C.after ((xs.take j).reverse ++ F)) B ∧ ∃ x w s' c' e',
          e ≤ e' + (j + 1) * attachCost G V C T N ∧
            AttachStop G V C S H J n s t l W c p xs depth j v x w s' c' e' o.regs o.mem := by
  refine (leads_attachFrom (ds := ds) rt lib coins undo types deep deep' site up start settled
    known valid size fits J.ws.length 0 s c e q m rfl jumps parts code locks states
    ⟨by rwa [List.take_zero, raise_nil], .refl, .refl, le_rfl, le_self_add, view, slots, loop, old,
      fun _ _ low => absurd low (Nat.not_lt_zero _)⟩ head
      (fun _ _ low => absurd low (Nat.not_lt_zero _)) cheap).mono ?_
  exact fun o => .imp_right fun ⟨here, j, v, B, _, rest⟩ => ⟨here, j, v, B, rest⟩

end BtcLean.Impl.ISA.RV64.Chain
