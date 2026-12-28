import BtcLean.Impl.ISA.RV64.Chain.BtcdVerifyDetach
import BtcLean.Impl.ISA.RV64.Chain.BtcdVerifyDone
import BtcLean.Impl.ISA.RV64.Chain.BtcdVerifyPlus
import BtcLean.Impl.ISA.RV64.Chain.BtcdVerifyStop
import BtcLean.Impl.ISA.RV64.Chain.BtcdVerifyTurn
import BtcLean.Impl.ISA.RV64.Chain.VerifyFailed
import BtcLean.Impl.ISA.RV64.Chain.VerifyPassed

/-!
  # The loops of btcd's verifyReorganizationValidity

  Checked claims:
  * `leads_verifyLoops`: the function loads the blocks to detach and checks the blocks to
    attach. Then it returns.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {V : IndexView} {C : CoinView} {S : Given} {H : HoldSite} {J : VerifyPlace}
  {n : List (Word × Nat)} {s : BestStore} {t g p : Word} {l : List BlockHeader}
  {xs ys F : List BtcLean.Block} {W : Word → Word} {c : CoinState} {depth e T N : Nat}
  {q : Nat → Word} {m : Memory}

/-- This bounds the cost of the loops for `a` blocks to detach and `b` blocks to attach. -/
def verifyCost (G : Program) (V : IndexView) (C : CoinView) (T N a b : Nat) : Nat :=
  a * detachCost G C T + b * attachCost G V C T N + b * V.total N

/-- The function runs both loops and returns. -/
theorem leads_verifyLoops (rt : Runtime G) (blocks : BlockLibrary G) (lib : IndexLibrary G V)
    (coins : CoinLibrary G V C H.b) (undo : UndoLibrary G V C H.b g) (types : SwitchTypes S)
    (jumps : Linked G.p BtcdJumpsRV64.image m) (parts : Linked G.p VerifyPart.image m)
    (code : Linked G.p C.code m) (locks : Linked G.p BtcdLockRV64.image m)
    (states : Linked G.p BtcdIndexRV64.image m) (deep : G.deep + 512 ≤ depth)
    (deep' : C.deep ≤ depth) (site : VerifySite G S H g J) (slots : VerifySlots H.sp H.b p J m)
    (run : HoldRun G V C S H (verifyFrame H.sp J) n s t l W c depth e q m)
    (down : Downward G C S c.stored J.vs xs F) (up : Upward G C S c.stored J.ws ys F)
    (chain : c.chain = xs ++ F) (branch : J.ws ≠ []) (head : DetachHead J 0 q)
    (start : ∀ B ∈ ys, B.header.hash ≠ C.params.genesis.header.hash) (settled : c.ahead = none)
    (view : c.view = some (p, xs ++ F)) (known : ∀ v ∈ J.ws, (v + 112#64, 1) ∈ s.status)
    (valid : ∀ (j : Nat) (v : Word) (B : BtcLean.Block), J.ws[j]? = some v → ys[j]? = some B →
      W v &&& 2#64 ≠ 0#64 → C.accepts (C.after ((ys.take j).reverse ++ F)) B ∧
        C.exist (C.after ((ys.take j).reverse ++ F)) B)
    (size : s.dirty.card + J.ws.length ≤ N) (even : J.back.toNat % 2 = 0)
    (fits : c.count + switchCount xs + switchCount ys ≤ T)
    (cheap : verifyCost G V C T N J.vs.length J.ws.length ≤ e) :
    Leads G.p G.lib ⟨0x2e0468#64, q, m⟩ fun o => o.pc = J.back ∧ o.regs 2 = H.sp + 416#64 ∧
      o.regs 27 = G.thread ∧ ∃ s' c' q',
        (VerifyResult J o.regs ∧ VerifyPassed G V C S H J (verifyFrame H.sp J) n s t l W c xs ys F
          depth s' c' (e - verifyCost G V C T N J.vs.length J.ws.length) q' o.mem) ∨
        o.regs 9 = ruleErrorTable ∧ ∃ k v B, VerifyFailed G V C S H J (verifyFrame H.sp J) n s t l
          W c xs ys F depth k v B s' c' (e - verifyCost G V C T N J.vs.length J.ws.length) q'
            o.mem := by
  unfold verifyCost at cheap ⊢
  refine ((leads_detachLoop (T := T) rt blocks lib coins undo types jumps parts code deep deep' site
    slots run down chain head settled view (by omega) (by omega)).frozen G.keep).bind ?_
  clear run slots head
  rintro ⟨at₁, q₁, heap₁⟩ ⟨⟨here₁, head, cs₁, c₁, more₁, count₁, view₁, run, slots, rows⟩, frozen⟩
  dsimp only at here₁ head run slots rows frozen
  rv_transport frozen
  subst here₁
  refine ((leads_verifyTurn lib coins parts site slots run branch head).frozen G.keep).bind ?_
  clear run slots head
  rintro ⟨at₂, q₂, heap₂⟩ ⟨⟨here₂, head, run, slots, loop, one₂, two₂⟩, frozen⟩
  dsimp only at here₂ head run slots loop one₂ two₂ frozen
  rv_transport frozen
  subst here₂
  have old := rows.same le_rfl one₂ two₂ (fun _ _ _ one => one) (fun _ _ one => one)
  refine ((leads_attachLoop (s := { s with coins := cs₁ }) (T := T) (N := N) rt lib coins undo
    types jumps parts code locks states deep deep' site (more₁.stored ▸ up) start
    (more₁.ahead.trans settled) known valid size (by omega) view₁ slots loop old run head
      (by omega)).frozen G.keep).bind ?_
  clear run slots head loop old rows
  rintro ⟨at₃, q₃, heap₃⟩ ⟨⟨here₃, head, pass, s₃, c₃, turn⟩ |
    ⟨here₃, j, v, B, here, at_, pass, fail, x, w, s₃, c₃, e₃, le₃, stop⟩, frozen⟩
  · dsimp only at here₃ head turn frozen
    rv_transport frozen
    subst here₃
    obtain ⟨run, more, moved, few, count, view₃, slots, loop, old, new⟩ := turn
    have moved : StoreLater s s₃ := ⟨moved.array, moved.room, moved.status⟩
    refine (leads_verifyDone parts site slots run head even).mono ?_
    rintro ⟨at₄, q₄, heap₄⟩ ⟨here₄, same, top, thread, result⟩
    dsimp only at here₄ same top thread result
    subst same
    rw [List.take_length] at run
    refine ⟨here₄, top, thread, s₃, c₃, q₃, .inl ⟨result, run.less (.refl _)
      (fun r mem => ⟨r, mem, .refl⟩) (by omega), more₁.trans more, moved, few, ?_, pass, old, new⟩⟩
    have := switchCount_le (xs := ys) (k := J.ws.length)
    omega
  · dsimp only at here₃ stop frozen
    rv_transport frozen
    subst here₃
    obtain ⟨run, more, moved, few, count, view₃, slots, cells, error⟩ := stop
    have moved : StoreLater s s₃ := ⟨moved.array, moved.room, moved.status⟩
    have lt := (List.getElem?_eq_some_iff.mp here).1
    dsimp only at few
    have part : (J.ws.length - j) * V.total (s.dirty.card + J.ws.length) ≤
        J.ws.length * V.total N := Nat.mul_le_mul (Nat.sub_le _ _) (lib.mono size)
    have part' : (j + 1) * attachCost G V C T N ≤ J.ws.length * attachCost G V C T N :=
      Nat.mul_le_mul_right _ lt
    refine (leads_failLoop (N := s.dirty.card + J.ws.length) lib coins parts locks states deep site
      (moved.status ▸ known) (fun v mem => ?_) up.nodup even slots cells error run here (by omega)
      (by omega)).mono ?_
    · obtain ⟨i, low, rfl⟩ := List.mem_iff_getElem.mp mem
      exact ⟨_, _, (up.2 i _ _ (List.getElem?_eq_getElem low)
        (List.getElem?_eq_getElem (up.1 ▸ low))).node⟩
    rintro ⟨at₄, q₄, heap₄⟩ ⟨here₄, top, thread, table, -, s₄, q', moved₄, few₄, run⟩
    dsimp only at here₄ top thread table run
    refine ⟨here₄, top, thread, s₄, c₃, q', .inr ⟨table, j, v, B, run.less (.refl _)
      (fun r mem => ⟨r, mem, .refl⟩) (by omega), more₁.trans more, moved.trans moved₄, few₄, ?_,
      view₃, here, at_, pass, fail⟩⟩
    have := switchCount_le (xs := ys) (k := j + 1)
    omega

end BtcLean.Impl.ISA.RV64.Chain
