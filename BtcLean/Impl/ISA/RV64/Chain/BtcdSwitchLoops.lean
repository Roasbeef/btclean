import BtcLean.Impl.ISA.RV64.Chain.BtcdSwitchDone
import BtcLean.Impl.ISA.RV64.Chain.BtcdSwitchDown
import BtcLean.Impl.ISA.RV64.Chain.BtcdSwitchFork
import BtcLean.Impl.ISA.RV64.Chain.BtcdSwitchUp
import BtcLean.Impl.ISA.RV64.Chain.BtcdSwitchView
import BtcLean.Impl.ISA.RV64.Chain.SwitchDone
import BtcLean.Impl.ISA.RV64.Chain.VerifyPassed

/-!
  # btcd's reorganizeChain behind verifyReorganizationValidity

  Checked claims:
  * `leads_switchLoops`: the function changes the best chain to the other branch, or the coin
    cache misses a coin.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {V : IndexView} {C : CoinView} {S : Given} {H : HoldSite} {J : VerifyPlace}
  {n : List (Word × Nat)} {s s₁ : BestStore} {t g back' t₁ o₁ f₁ : Word} {l : List BlockHeader}
  {W : Word → Word} {c c₁ : CoinState} {P : BtcLean.Block} {xs ys F : List BtcLean.Block}
  {depth e T : Nat} {q : Nat → Word} {m : Memory}

/-- This bounds the cost of the loops and of the log lines for `a` blocks to detach and `b` blocks
to attach. -/
def loopCost (G : Program) (C : CoinView) (T a b : Nat) : Nat :=
  13 * G.fee + a * (3 * C.cost T) + b * connectStepCost G C T

/-- The function changes the best chain to the other branch, or the coin cache misses a coin. -/
theorem leads_switchLoops (rt : Runtime G) (lib : IndexLibrary G V)
    (coins : CoinLibrary G V C H.b) (undo : UndoLibrary G V C H.b g) (types : SwitchTypes S)
    (types' : BtcdTypes S) (logs : LogTypes S)
    (type : Constant S btcdRV64SpentOutputTypeBase btcdRV64SpentOutputType)
    (logger : InfoLogger G S 0xa87720#64 t₁ o₁ f₁) (jumps : Linked G.p BtcdJumpsRV64.image m)
    (views : Linked G.p BtcdViewRV64.image m) (parts : Linked G.p SwitchPart.image m)
    (code : Linked G.p C.code m) (states : Linked G.p BtcdIndexRV64.image m)
    (deep : G.deep + 512 ≤ depth) (deep' : C.deep ≤ depth) (site : SwitchSite G S H g J)
    (plan : SwitchPlan G C S W s.status c t l J.vs J.ws xs ys F P)
    (passed : VerifyPassed G V C S H J (switchFrame H.sp J) n s t l W c xs ys F depth s₁ c₁ e q m)
    (result : VerifyResult J q) (saved : readLE m H.sp 8 = back')
    (chain : readLE m (H.sp + 256#64) 8 = H.b) (down : readLE m (H.sp + 264#64) 8 = J.down)
    (up : readLE m (H.sp + 272#64) 8 = J.up) (even : back'.toNat % 2 = 0)
    (fits : c.count + 2 * (switchCount xs + switchCount ys) + P.size ≤ T)
    (tall : F.length + ys.length < 2 ^ 31)
    (cheap : loopCost G C T J.vs.length J.ws.length ≤ e) :
    Leads G.p G.lib ⟨0x2dfcc4#64, q, m⟩ fun o => o.pc = back' ∧ o.regs 2 = H.sp + 248#64 ∧
      o.regs 27 = G.thread ∧
      ((o.regs 10 = 0#64 ∧ o.regs 11 = 0#64 ∧ ∃ x s' c' q',
        SwitchDone G V C S H J.ws (switchFrame H.sp J) n s (raise W J.ws 2#64) c ys F depth T x s'
          c' (e - loopCost G C T J.vs.length J.ws.length) q' o.mem) ∨
      o.regs 10 ≠ 0#64 ∧ o.regs 10 ≠ ruleErrorTable ∧ ∃ j x B s' q',
        SwitchMissing G V C S H J (switchFrame H.sp J) n s (back S t J.vs.length)
          (raise W J.ws 2#64) ys F depth j x B s' (e - loopCost G C T J.vs.length J.ws.length) q'
            o.mem) := by
  unfold loopCost at cheap ⊢
  obtain ⟨run, more, moved, few, count, passing, old, new⟩ := passed
  have plan₁ := plan.more more
  have one := plan.one
  have two := plan.two
  have some₁ : J.vs ≠ [] := fun nil => plan.old (List.length_eq_zero_iff.mp (by
    rw [← one, nil]; rfl))
  have some₂ : J.ws ≠ [] := fun nil => plan.new (List.length_eq_zero_iff.mp (by
    rw [← two, nil]; rfl))
  refine ((leads_switchView rt lib coins types jumps states views parts deep site result run
    saved chain down up plan₁.tip plan₁.settled (by omega)).frozen G.keep).bind ?_
  clear run
  rintro ⟨at₁, q₁, heap₁⟩ ⟨⟨here₁, cs, p, head, slots, run, same₁, same₂, same₃⟩, frozen⟩
  dsimp only at here₁ head slots run same₁ same₂ same₃ frozen
  rv_transport frozen
  subst here₁
  have low := run.index.view.chain
  obtain ⟨y₂, b, eqL⟩ := List.exists_cons_of_ne_nil run.index.some
  obtain ⟨B₀, first⟩ : ∃ B, (xs ++ [P])[0]? = some B :=
    ⟨_, List.getElem?_eq_getElem (by rw [List.length_append, List.length_singleton]; omega)⟩
  have turn : RemoveTurn G V C S H J n s₁ back' p t (raise W J.ws 2#64) c₁ xs ys F P depth 0
      { s₁ with coins := cs } { c₁ with view := some (p, c₁.chain), inputs := none }
        (e - 2 * G.fee) q₁ heap₁ := by
    refine ⟨?_, plan₁.chain, rfl, fun _ _ _ => id, plan₁.settled,
      congrArg (fun a => some (p, a)) plan₁.chain, rfl, fun no => absurd rfl no, ⟨B₀, first, ?_⟩,
      fun j B _ at_ => ?_, new.same le_rfl same₃ fun _ _ _ one => one, slots⟩
    · rw [List.drop_zero, ← plan₁.chain, ← plan₁.tip]
      exact run
    · exact Nat.le_add_right _ _
    · exact old.same le_rfl same₁ same₂ (fun _ _ _ one => one) (fun _ _ one => one) j B
        (one ▸ (List.getElem?_eq_some_iff.mp at_).1) at_
  clear run slots same₁ same₂ same₃ old new
  refine ((leads_switchDown (T := T) lib coins undo parts code deep' site plan₁ turn head (by omega)
    (by omega)).frozen G.keep).bind ?_
  clear turn head
  rintro ⟨at₁, q₁, heap₁⟩ ⟨⟨here₁, head, s₂, c₂, turn⟩, frozen⟩
  dsimp only at here₁ head turn frozen
  rv_transport frozen
  subst here₁
  obtain ⟨run, chain₂, stored₂, loads₂, settled₂, -, status₂, clean₂, ⟨B₁, last, count₂⟩, -,
    new, slots⟩ := turn
  have none : xs.drop J.vs.length = [] := List.drop_eq_nil_of_le (by omega)
  rw [none, List.nil_append] at run chain₂
  obtain rfl : P = B₁ := by
    rw [List.getElem?_append_right (by omega), one, Nat.sub_self] at last
    exact Option.some.inj last
  have most := switchCount_le (xs := xs) (k := J.vs.length)
  obtain ⟨a, under⟩ := plan.under
  have fork := run.index.view.chain
  rw [under] at fork
  refine ((leads_switchFork lib coins parts site slots run some₂ head).frozen G.keep).bind ?_
  clear run slots head
  rintro ⟨at₁, q₁, heap₁⟩ ⟨⟨here₁, head, run, slots, slot, same₃⟩, frozen⟩
  dsimp only at here₁ head run slots slot same₃ frozen
  rv_transport frozen
  subst here₁
  have turn : ConnectTurn G V C S H J n s back' p t (back S t J.vs.length) (raise W J.ws 2#64) c₂
      ys F depth 0 (back S t J.vs.length) s₂ c₂ (e - 2 * G.fee - J.vs.length * (3 * C.cost T)) q₁
        heap₁ :=
    ⟨run, rfl, chain₂, rfl, fun _ _ _ => id, settled₂, status₂.trans moved.status, clean₂ (by
      rw [ne_eq, List.length_eq_zero_iff]
      exact some₁), Nat.le_add_right _ _, fun j B lt => absurd lt (Nat.not_lt_zero _),
      new.same le_rfl same₃ fun _ _ _ one => one, slots, slot⟩
  clear run slots same₃ new
  refine ((leads_switchUp (T := T) rt lib coins type jumps parts code deep deep' site
    (stored₂ ▸ plan₁.up) turn head even (by omega) tall (by omega)).frozen G.keep).bind ?_
  clear turn head
  rintro ⟨at₁, q₁, heap₁⟩ ⟨⟨here₁, x, s₃, c₃, head, turn⟩ |
    ⟨here₁, some, other, top, thread, j, x, B, s₃, q', out⟩, frozen⟩
  · dsimp only at here₁ head turn frozen
    rv_transport frozen
    subst here₁
    obtain ⟨run, tip, chain₃, stored₃, loads₃, settled₃, status₃, clean₃, count₃, exist, -,
      slots, slot⟩ := turn
    rw [List.take_of_length_le (le_of_eq two.symm)] at run chain₃ count₃
    obtain ⟨y₃, l₃, eq₃⟩ := List.exists_cons_of_ne_nil run.index.some
    refine (leads_switchDone (y₃ := y₃) rt lib coins types' logs logger jumps parts deep site
      slots run head slot (fun _ => ⟨_, _, fork⟩) (eqL ▸ low) (by rw [eq₃]; rfl) even
        (by omega)).mono ?_
    rintro o ⟨here, r₁₀, r₁₁, top, thread, q', run⟩
    refine ⟨here, top, thread, .inl ⟨r₁₀, r₁₁, x, s₃, c₃, q', run.less (.refl _)
      (fun r mem => ⟨r, mem, .refl⟩) (by omega), ?_, chain₃,
      stored₃.trans (stored₂.trans more.stored),
      fun x B n one => loads₃ x B n (loads₂ x B n (more.blocks x B n one)), settled₃, status₃,
      clean₃, by omega,
      fun j B at_ => exist j B (two ▸ (List.getElem?_eq_some_iff.mp at_).1) at_⟩⟩
    obtain ⟨i, eq⟩ := Nat.exists_eq_add_one_of_ne_zero (List.length_pos_iff.mpr some₂).ne'
    rw [eq, List.getElem?_cons_succ] at tip
    rw [List.getLast?_eq_getElem?, eq]
    exact tip
  · exact .done ⟨here₁, top, thread, .inr ⟨some, other, j, x, B, s₃, q',
      out.state.less (.refl _) (fun r mem => ⟨r, mem, .refl⟩) (by omega), out.tip, out.status,
      out.clean, out.block, out.exist, out.missing⟩⟩

end BtcLean.Impl.ISA.RV64.Chain
