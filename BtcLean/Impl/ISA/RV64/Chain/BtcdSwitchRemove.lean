import BtcLean.Impl.ISA.RV64.Chain.Go.Triples
import BtcLean.Impl.ISA.RV64.Chain.HoldMove
import BtcLean.Impl.ISA.RV64.Chain.HoldTactic
import BtcLean.Impl.ISA.RV64.Chain.RemoveTurn
import BtcLean.Impl.ISA.RV64.Chain.SwitchHead
import BtcLean.Impl.ISA.RV64.Chain.SwitchParts
import BtcLean.Impl.ISA.RV64.Chain.SwitchSite

/-!
  # btcd's reorganizeChain removes a block

  Checked claims:
  * `leads_switchRemove`: one iteration of the loop changes the view and removes the last block
    from the best chain.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages BtcLean.Impl.ISA.BlockRules
open Wide Go

variable {G : Program} {V : IndexView} {C : CoinView} {S : Given} {H : HoldSite} {J : VerifyPlace}
  {n : List (Word × Nat)} {s : BestStore} {t g p v back' : Word} {l : List BlockHeader}
  {W : Word → Word} {c : CoinState} {B P : BtcLean.Block} {vs : List BtcLean.Block}
  {a : List BlockHeader} {depth e k T : Nat} {q : Nat → Word} {m : Memory}

set_option maxRecDepth 65536 in
/-- One iteration changes the view and removes the last block from the best chain. The block `P`
comes before it. -/
theorem leads_switchRemove (lib : IndexLibrary G V) (coins : CoinLibrary G V C H.b)
    (undo : UndoLibrary G V C H.b g) (parts : Linked G.p SwitchPart.image m)
    (code : Linked G.p C.code m) (deep : G.deep + 512 ≤ depth) (deep' : C.deep ≤ depth)
    (site : SwitchSite G S H g J) (slots : SwitchSlots H.sp back' H.b p t J m)
    (run : HoldRun G V C S H (switchFrame H.sp J) n s v l W c depth e q m)
    (here : J.vs[k]? = some v) (head : SwitchHead J p v k q) (chain : c.chain = B :: vs)
    (settled : c.ahead = none) (view : c.view = some (p, B :: vs))
    (tip : l = B.header :: P.header :: a) (tip' : P.header :: a = (C.after vs).headers)
    (node : ChainAt G S v l) (stored : c.stored P.header.hash = some P)
    (block : c.blocks (readLE m (J.one + BitVec.ofNat 64 (8 * k)) 8) B (vs.length + 1))
    (spent : c.spent (readLE m (J.two + BitVec.ofNat 64 (24 * k)) 8,
      readLE m (J.two + BitVec.ofNat 64 (24 * k) + 8#64) 8) B)
    (passes : BlockPasses C.pow C.params (C.after vs) B)
    (fits : c.count + 3 * B.size + P.size ≤ T) (cheap : 3 * C.cost T ≤ e) :
    Leads G.p G.lib ⟨0x2dd8de#64, q, m⟩ fun o => o.pc = 0x2dd8de#64 ∧
      SwitchHead J p (S.data v) (k + 1) o.regs ∧ ∃ s' j, s'.status = s.status ∧ s'.dirty = ∅ ∧
        j ≤ c.count + 3 * B.size + P.size ∧ HoldRun G V C S H (switchFrame H.sp J) n s' (S.data v)
          (P.header :: a) W { c with
            chain := vs
            view := some (p, vs)
            inputs := none
            spent := fun w B' => c.spent w B' ∧ B' ∈ vs
            count := j } depth (e - 3 * C.cost T) o.regs o.mem ∧
        SwitchSlots H.sp back' H.b p t J o.mem ∧ Same (J.one, 8 * J.vs.length) m o.mem ∧
        Same (J.two, 24 * J.vs.length) m o.mem ∧ Same (J.three, 8 * J.ws.length) m o.mem := by
  obtain ⟨back, chain', down, up, old, place, size₂, size, size₃, one, two, three⟩ := slots
  obtain ⟨store, cache, cache', high, frame, spill, own₁, own₂, own₃, few, few', lists,
    kept⟩ := id site
  obtain ⟨r₅, r₆, r₇, r₁₀⟩ := head
  have lt : k < J.vs.length := (List.getElem?_eq_some_iff.mp here).1
  obtain ⟨y, mem, at_, some, elem, -⟩ :=
    (lists.same fun r mem => run.quiet r (kept r mem)).one.step here
  rw [at_] at r₅
  have shown := lists.shown _ (.tail _ (.tail _ (List.mem_append_left _ (mem_elements mem))))
  have away := run.clear _ (kept _ (.tail _ (.tail _ (List.mem_append_left _ (mem_elements mem)))))
  obtain ⟨-, type, value⟩ := elem
  subst tip
  have shown₃ := node.1.shown
  have own₃ := node.1.own
  have small : ¬(BitVec.ofNat 64 J.vs.length).toNat ≤ (BitVec.ofNat 64 k).toNat := by bv_omega
  have part₁ := word_part J.one lt
  have part₂ := triple_part J.two lt
  have item₁ := word_owned own₁ lt
  have item₂ := triple_owned own₂ lt
  hold_facts
  have far₁ : Away (J.one, 8 * J.vs.length) [(J.two, 24 * J.vs.length), (H.sp, 248),
    (H.sp + 256#64, 24)] := by region
  have far₂ : Away (J.two, 24 * J.vs.length) [(J.one, 8 * J.vs.length), (H.sp, 248),
    (H.sp + 256#64, 24)] := by region
  obtain ⟨d₁, place₁⟩ : ∃ d, J.one + BitVec.ofNat 64 (8 * k) = d := ⟨_, rfl⟩
  obtain ⟨d₂, place₂⟩ : ∃ d, J.two + BitVec.ofNat 64 (24 * k) = d := ⟨_, rfl⟩
  rw [place₁] at part₁ item₁ block
  rw [place₂] at part₂ item₂ spent
  have slot₁ : BitVec.ofNat 64 k <<< 3 + J.one = d₁ := by bv_omega
  have slot₂ : BitVec.ofNat 64 k * 24#64 + J.two = d₂ := by bv_omega
  obtain ⟨shown₁, input₁, shown₂, input₂, method, even⟩ := id store
  have away₁ : Away (d₁, 8) [(J.two, 24 * J.vs.length), (H.sp, 248), (H.sp + 256#64, 24)] :=
    fun r mem => (far₁ r mem).mono part₁
  have away₂ : Away (d₂, 24) [(J.one, 8 * J.vs.length), (H.sp, 248), (H.sp + 256#64, 24)] :=
    fun r mem => (far₂ r mem).mono part₂
  go_run
  rw [ite_eq_right some]
  go_run
  rw [ite_eq_right small]
  go_run 58
  rw [slot₁]
  obtain ⟨w, data₁⟩ : ∃ w, readLE m d₁ 8 = w := ⟨_, rfl⟩
  obtain ⟨u, data₂⟩ : ∃ u, readLE m d₂ 8 = u := ⟨_, rfl⟩
  obtain ⟨j, data₃⟩ : ∃ j, readLE m (d₂ + 8#64) 8 = j := ⟨_, rfl⟩
  rw [data₁] at block
  rw [data₂, data₃] at spent
  go_run
  hold_call (run.scratch lib coins ?_ ?_ ?_).fetch (B := B) (p := p) (vs := B :: vs) (vs' := vs)
    (j := vs.length + 1) (T := T) lib coins undo code deep' ?_ ?_ cache' ?_ ?_ settled ?_ view
    passes ?_ ?_ ?_ with [cs₁, k₁, q₁, heap] ⟨le₁, ok₁⟩
  have two₁ : Same (J.two, 24 * J.vs.length) m heap := by region
  replace data₂ := (two₁.read (.trans (by region) part₂)).trans data₂
  replace data₃ := (two₁.read (.trans (by region) part₂)).trans data₃
  go_run
  rw [ite_eq_right small]
  go_run 106
  rw [slot₂]
  go_run
  hold_call (run.scratch lib coins ?_ ?_ ?_).undo (B := B) (p := p) (vs := vs) (T := T) lib coins
    undo code deep' ?_ ?_ ?_ ?_ ?_ settled ?_ ?_ view rfl passes ?_ ?_ ?_
    with [cs₂, k₂, q₂, heap] ⟨le₂, ok₂⟩
  go_run
  hold_call (run.scratch lib coins ?_ ?_ ?_).remove (B := B) (P := P) (p := p) (vs := vs) (a := a)
    (T := T) coins undo code store deep' ?_ ?_ ?_ ?_ ?_ chain settled rfl rfl tip' ?_ stored
    passes ?_ ?_ ?_ with [s₃, k₃, q₃, heap] ⟨ok₃, status, clean, le₃⟩
  obtain ⟨y', -, at', -, ⟨list, -⟩, next⟩ :=
    (lists.same fun r mem => run.quiet r (kept r mem)).one.step here
  obtain rfl : y = y' := at_.symm.trans at'
  go_run
  rw [ite_eq_right lists.some.1]
  have more : BitVec.ofNat 64 k + 1#64 = BitVec.ofNat 64 (k + 1) := (BitVec.ofNat_add k 1).symm
  rcases next with ⟨link, stop⟩ | ⟨link, other⟩
  · go_run 14
    refine .done ⟨rfl, ⟨stop.symm, ?_, ?_, ?_⟩, s₃, k₃, status, clean, ?_, ((run.scratch lib
      coins ?_ ?_ ?_).forget coins rfl rfl (fun _ _ _ one => one) (fun _ _ one => one)
        (.inl ⟨rfl, rfl⟩) rfl rfl).less (.refl _) (fun r mem => ⟨r, mem, .refl⟩) ?_,
      ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    all_goals hold_side
  · go_run
    rw [ite_eq_right other.symm]
    go_run 14
    refine .done ⟨rfl, ⟨?_, ?_, ?_, ?_⟩, s₃, k₃, status, clean, ?_, ((run.scratch lib coins ?_ ?_
      ?_).forget coins rfl rfl (fun _ _ _ one => one) (fun _ _ one => one) (.inl ⟨rfl, rfl⟩) rfl
        rfl).less (.refl _) (fun r mem => ⟨r, mem, .refl⟩) ?_,
      ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    all_goals hold_side

end BtcLean.Impl.ISA.RV64.Chain
