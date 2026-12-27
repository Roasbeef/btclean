import BtcLean.Impl.ISA.RV64.Chain.BtcdVerifyWhole
import BtcLean.Impl.ISA.RV64.Chain.SwitchParts
import BtcLean.Impl.ISA.RV64.Chain.SwitchSite
import BtcLean.Impl.ISA.RV64.Chain.SwitchSlots

/-!
  # btcd's reorganizeChain calls verifyReorganizationValidity

  Checked claims:
  * `leads_switchCall`: the function goes on with the arrays of the callee, or it returns the
    error of the callee.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {V : IndexView} {C : CoinView} {S : Given} {H : HoldSite}
  {b f n : List (Word × Nat)} {s : BestStore} {t g sp D L : Word} {l : List BlockHeader}
  {ds ls vs ws : List Word} {xs ys F : List BtcLean.Block} {P : BtcLean.Block} {W : Word → Word}
  {c : CoinState} {depth d e T N : Nat} {q : Nat → Word} {m : Memory}

/-- The frame and the spill area. -/
abbrev switchOpen (sp : Word) : List (Word × Nat) := [(sp, 248), (sp + 256#64, 24)]

/-- This bounds the cost of verifyReorganizationValidity for `a` blocks to detach and `b` blocks
to attach. -/
def checkCost (G : Program) (V : IndexView) (C : CoinView) (T N a b : Nat) : Nat :=
  openCost G a b + verifyCost G V C T N a b

set_option maxRecDepth 65536 in
/-- The function calls verifyReorganizationValidity. -/
theorem leads_switchCall (rt : Runtime G) (blocks : BlockLibrary G) (lib : IndexLibrary G V)
    (coins : CoinLibrary G V C H.b) (undo : UndoLibrary G V C H.b g) (types : SwitchTypes S)
    (jumps : Linked G.p BtcdJumpsRV64.image m) (views : Linked G.p BtcdViewRV64.image m)
    (starts : Linked G.p SwitchPart.image m) (parts : Linked G.p VerifyPart.image m)
    (code : Linked G.p C.code m) (locks : Linked G.p BtcdLockRV64.image m)
    (states : Linked G.p BtcdIndexRV64.image m)
    (run : HoldRun G V C S H f n s t l W c depth e q m) (at_ : H.sp = sp + 248#64)
    (split : d + 656 ≤ depth) (deep : G.deep + 512 ≤ d) (deep' : C.deep ≤ d)
    (use : Covered [(sp + 256#64, 24)] f) (leave : Covered b f)
    (far : ∀ r ∈ b, Away r [(sp + 256#64, 24)])
    (spill : Owned G.p.readable G.p.writable 8 (sp + 256#64, 24))
    (even : (q 1).toNat % 2 = 0) (a₀ : q 10 = H.b) (a₁ : q 11 = D) (a₂ : q 12 = L)
    (lists : SwitchLists G m D L ds ls vs ws)
    (kept : ∀ r ∈ listRanges D L ds ls, r ∈ b ++ H.kept)
    (plan : SwitchPlan G C S W s.status c t l vs ws xs ys F P)
    (store : StoreSite G S H.b g) (cache : Shown G.p.readable 8 (H.b + 184#64, 8))
    (cache' : Within S.I (H.b + 184#64, 8)) (index : Shown G.p.readable 8 (H.b + 160#64, 16))
    (size : s.dirty.card + ws.length ≤ N) (fits : c.count + switchCount xs + switchCount ys ≤ T)
    (cheap : checkCost G V C T N vs.length ws.length ≤ e) :
    Leads G.p G.lib ⟨0x2dd7b8#64, q, m⟩ fun o => ∃ J s' c' e',
      J = ⟨D, L, ds, ls, vs, ws, J.one, J.two, J.three, 0x2dd7ec#64⟩ ∧
      e ≤ e' + checkCost G V C T N vs.length ws.length ∧
      ((o.pc = 0x2dd7ec#64 ∧ SwitchSite G S (H.inner sp b m) g J ∧ VerifyResult J o.regs ∧
          VerifyPassed G V C S (H.inner sp b m) J (switchFrame sp J) (verifyArrays J ++ n) s t l W
            c xs ys F (d + 408) s' c' e' o.regs o.mem ∧ readLE o.mem sp 8 = q 1 ∧
          readLE o.mem (sp + 256#64) 8 = H.b ∧ readLE o.mem (sp + 264#64) 8 = D ∧
          readLE o.mem (sp + 272#64) 8 = L) ∨
        o.pc = q 1 ∧ o.regs 10 = ruleErrorTable ∧ o.regs 2 = H.sp ∧ o.regs 27 = G.thread ∧
          ∃ k v B q', VerifyFailed G V C S (H.inner sp b m) J (switchOpen sp) n s t l W c xs ys F
            (d + 408) k v B s' c' e' q' o.mem) := by
  unfold checkCost at cheap ⊢
  have sub : sp = H.sp - BitVec.ofNat 64 248 := by rw [at_]; bv_omega
  have top' : q 2 = sp + 248#64 := run.top.trans at_
  have bound := Stack.bound_below run.now.stack (n := 120) (e := 18446744073709551496) rfl
    (by omega)
  rw [at_] at bound
  have guard := run.now.world.guard
  have guard_in := run.now.world.guard_in
  have thread := run.thread
  have frame := Stack.owned run.now.stack (n := 248) (by omega) (by decide)
  rw [← sub] at frame
  have high : sp.toNat + 248 ≤ G.top := by
    have low := run.now.stack.low
    have top := run.now.stack.high
    rw [sub, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  have was := run
  replace run := run.enter (d := d + 408) (a := [(sp + 256#64, 24)])
    (q' := Btcd.RiscV.put q 2 sp) sub (by omega) (by decide) use (List.pairwise_singleton _ _)
      leave far rfl thread
  simp only [BitVec.add_assoc, addLiterals] at bound
  hold_facts
  clear top
  go_run
  rw [ite_eq_left bound]
  go_run
  refine ((leads_verify (H := H.inner sp b m) (sp := sp + 18446744073709551208#64)
    (b := [(sp, 8), (sp + 32#64, 216), (sp + 256#64, 24)]) (T := T) (N := N) rt blocks lib coins
      undo types jumps views parts code locks states (run.scratch lib coins ?_ ?_ ?_) ?_
      (Nat.le_refl _) deep deep' ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (lists.same ?_)
      (fun r mem => List.mem_append_right _ (kept r mem)) plan store cache cache' index size fits
      cheap).frozen G.keep).bind ?_
  all_goals try hold_side
  · refine List.forall_mem_cons.mpr ⟨?_, List.forall_mem_cons.mpr ⟨?_,
      List.forall_mem_singleton.mpr ?_⟩⟩ <;> region
  · intro r mem x hit
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · unfold Hits at hit
      dsimp only at hit
      by_cases one : (x - sp).toNat < 8
      · exact ⟨(sp, 8), .tail _ (.head _), one⟩
      · by_cases two : (x - sp).toNat < 32
        · exact ⟨_, .head _, by unfold Hits; dsimp only; bv_omega⟩
        · exact ⟨(sp + 32#64, 216), .tail _ (.tail _ (.head _)), by
            unfold Hits; dsimp only; bv_omega⟩
    · exact ⟨_, .tail _ (.tail _ (.tail _ (.head _))), hit⟩
  · intro r mem
    exact (run.scratch lib coins (by hold_side) rfl rfl).quiet r (kept r mem)
  rintro ⟨at₁, q₁, heap₁⟩ ⟨⟨here₁, same, J, s', c', e', eq, le, out⟩, frozen⟩
  dsimp only at here₁ same out frozen
  have same₁ := same _ (.head _)
  have same₂ := same _ (.tail _ (.tail _ (.head _)))
  have b₁ : readLE heap₁ sp 8 = q 1 :=
    (same₁.read (by region)).trans (by simp only [readMemory])
  have b₂ : readLE heap₁ (sp + 256#64) 8 = H.b :=
    (same₂.read (by region)).trans (by simp only [readMemory])
  have b₃ : readLE heap₁ (sp + 264#64) 8 = D :=
    (same₂.read (by region)).trans (by simp only [readMemory])
  have b₄ : readLE heap₁ (sp + 272#64) 8 = L :=
    (same₂.read (by region)).trans (by simp only [readMemory])
  clear run same same₁ same₂
  rv_transport frozen
  subst here₁
  rcases out with ⟨result, passed, own⟩ | ⟨table, k, v, B, failed⟩
  · refine .done ⟨J, s', c', e', eq, le, .inl ⟨rfl, ?_, result, passed, b₁, b₂, b₃, b₄⟩⟩
    rw [eq] at own ⊢
    exact ⟨store, cache, cache', high, frame, spill, own _ (.head _), own _ (.tail _ (.head _)),
      own _ (.tail _ (.tail _ (.head _))), plan.few, plan.few', lists, kept⟩
  · have top := failed.run.top
    go_run
    go_run
    rw [even_target _ even]
    refine .done ⟨J, s', c', e', eq, le, .inr ⟨rfl, rfl, at_.symm, failed.run.thread, k, v,
      B, _, failed⟩⟩

end BtcLean.Impl.ISA.RV64.Chain
