import BtcLean.Impl.ISA.RV64.Chain.BtcdSwitchCall
import BtcLean.Impl.ISA.RV64.Chain.BtcdSwitchLoops

/-!
  # btcd's reorganizeChain

  Checked claims:
  * `leads_reorganize`: the function changes the best chain to the other branch. If a check
    fails, then it marks the nodes of the branch and returns an error.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {V : IndexView} {C : CoinView} {S : Given} {H : HoldSite}
  {b f n : List (Word × Nat)} {s : BestStore} {t g sp D L t₁ o₁ f₁ : Word} {l : List BlockHeader}
  {ds ls vs ws : List Word} {xs ys F : List BtcLean.Block} {P : BtcLean.Block} {W : Word → Word}
  {c : CoinState} {depth d e T N : Nat} {q : Nat → Word} {m : Memory}

/-- This bounds the cost of reorganizeChain for `a` blocks to detach and `b` blocks to attach. -/
def reorganizeCost (G : Program) (V : IndexView) (C : CoinView) (T N a b : Nat) : Nat :=
  checkCost G V C T N a b + loopCost G C T a b

/-- The function changes the best chain to the other branch. It does not change the ranges `b` of
its caller. -/
theorem leads_reorganize (rt : Runtime G) (blocks : BlockLibrary G) (lib : IndexLibrary G V)
    (coins : CoinLibrary G V C H.b) (undo : UndoLibrary G V C H.b g) (types : SwitchTypes S)
    (types' : BtcdTypes S) (logs : LogTypes S)
    (type : Constant S btcdRV64SpentOutputTypeBase btcdRV64SpentOutputType)
    (logger : InfoLogger G S 0xa77560#64 t₁ o₁ f₁)
    (jumps : Linked G.p BtcdJumpsRV64.image m) (views : Linked G.p BtcdViewRV64.image m)
    (starts : Linked G.p SwitchPart.image m) (parts : Linked G.p VerifyPart.image m)
    (code : Linked G.p C.code m) (locks : Linked G.p BtcdLockRV64.image m)
    (states : Linked G.p BtcdIndexRV64.image m)
    (run : HoldRun G V C S H f n s t l W c depth e q m) (at_ : H.sp = sp + 248#64)
    (split : d + 656 ≤ depth) (deep : G.deep + 512 ≤ d) (deep' : C.deep ≤ d)
    (use : Covered [(sp + 256#64, 24)] f) (leave : Covered b f)
    (far : ∀ r ∈ b, Away r [(sp + 256#64, 24)])
    (cover : ∀ r ∈ f, ∀ x, Hits r x → ∃ u ∈ [(sp + 256#64, 24)] ++ b, Hits u x)
    (spill : Owned G.p.readable G.p.writable 8 (sp + 256#64, 24))
    (even : (q 1).toNat % 2 = 0) (a₀ : q 10 = H.b) (a₁ : q 11 = D) (a₂ : q 12 = L)
    (lists : SwitchLists G m D L ds ls vs ws)
    (kept : ∀ r ∈ listRanges D L ds ls, r ∈ b ++ H.kept)
    (plan : SwitchPlan G C S W s.status c t l vs ws xs ys F P)
    (store : StoreSite G S H.b g) (cache : Shown G.p.readable 8 (H.b + 184#64, 8))
    (cache' : Within S.I (H.b + 184#64, 8)) (index : Shown G.p.readable 8 (H.b + 160#64, 16))
    (size : s.dirty.card + ws.length ≤ N)
    (fits : c.count + 2 * (switchCount xs + switchCount ys) + P.size ≤ T)
    (tall : F.length + ys.length < 2 ^ 31)
    (cheap : reorganizeCost G V C T N vs.length ws.length ≤ e) :
    Leads G.p G.lib ⟨0x2dd7b8#64, q, m⟩ fun o => o.pc = q 1 ∧ (∀ r ∈ b, Same r m o.mem) ∧
      ((o.regs 10 = 0#64 ∧ o.regs 11 = 0#64 ∧ Passing C ys F ws.length ∧ ∃ x s' c',
        SwitchDone G V C S H ws f n s (raise W ws 2#64) c ys F depth T x s' c'
          (e - reorganizeCost G V C T N vs.length ws.length) o.regs o.mem) ∨
      (o.regs 10 = ruleErrorTable ∧ ∃ J k v B s' c', J.vs = vs ∧ J.ws = ws ∧
        VerifyFailed G V C S H J f n s t l W c xs ys F depth k v B s' c'
          (e - reorganizeCost G V C T N vs.length ws.length) o.regs o.mem) ∨
      o.regs 10 ≠ 0#64 ∧ o.regs 10 ≠ ruleErrorTable ∧ Passing C ys F ws.length ∧ ∃ J j x B s',
        J.vs = vs ∧ J.ws = ws ∧ SwitchMissing G V C S H J f n s (back S t vs.length)
          (raise W ws 2#64) ys F depth j x B s'
            (e - reorganizeCost G V C T N vs.length ws.length) o.regs o.mem) := by
  unfold reorganizeCost at cheap ⊢
  have was := run
  have inner : (sp + 256#64, 24) ∈ switchOpen sp := .tail _ (.head _)
  refine ((leads_switchCall (T := T) (N := N) rt blocks lib coins undo types jumps views starts
    parts code locks states run at_ split deep deep' use leave far spill even a₀ a₁ a₂ lists kept
      plan store cache cache' index size (by omega) (by omega)).frozen G.keep).bind ?_
  clear run
  rintro ⟨at₁, q₁, heap₁⟩ ⟨⟨J, s₁, c₁, e₁, eq, le, ⟨here₁, site, result, passed, b₁, b₂, b₃, b₄⟩ |
    ⟨here₁, table, top, thread, k, v, B, q', failed⟩⟩, frozen⟩
  · dsimp only at here₁ result passed b₁ b₂ b₃ b₄ frozen
    rv_transport frozen
    subst here₁
    have two : J.ws = ws := by rw [eq]
    have one : J.vs = vs := by rw [eq]
    have down : J.down = D := by rw [eq]
    have up : J.up = L := by rw [eq]
    subst one two down up
    have passing := passed.passing
    refine (leads_switchLoops (H := H.inner sp b m) (T := T) rt lib coins undo types types' logs
      type logger jumps views starts code states (by omega) (by omega) site plan passed result b₁ b₂
        b₃ b₄ even fits tall (by omega)).mono ?_
    rintro ⟨at₂, q₂, heap₂⟩ ⟨here₂, top, thread, out⟩
    dsimp only at here₂ top thread out
    refine ⟨here₂, ?_, ?_⟩
    · intro r mem
      rcases out with ⟨-, -, x, s', c', q', out⟩ | ⟨-, -, j, x, B, s', q', out⟩
      · exact out.run.quiet r (List.mem_append_left _ mem)
      · exact out.state.quiet r (List.mem_append_left _ mem)
    · rcases out with ⟨r₁₀, r₁₁, x, s', c', q', out⟩ | ⟨some, other, j, x, B, s', q', out⟩
      · exact .inl ⟨r₁₀, r₁₁, passing, x, s', c', was.leave (g := []) (out.run.less (.refl _)
          (fun r mem => ⟨r, List.mem_append_right _ mem, .refl⟩) (by omega))
            (List.forall_mem_singleton.mpr (List.mem_append_right (verifyArrays J) inner)) cover
              (List.nil_sublist _) (fun _ mem => nomatch mem) (fun _ mem => nomatch mem)
                (top.trans at_.symm) thread,
          out.tip, out.chain, out.stored, out.blocks, out.settled, out.status, out.clean, out.count,
          out.exist⟩
      · exact .inr (.inr ⟨some, other, passing, J, j, x, B, s', rfl, rfl,
          was.toHoldState.leave (g := []) (out.state.less (.refl _)
            (fun r mem => ⟨r, List.mem_append_right _ mem, .refl⟩) (by omega))
              (List.forall_mem_singleton.mpr (List.mem_append_right (verifyArrays J) inner)) cover
                (List.nil_sublist _) (fun _ mem => nomatch mem) (fun _ mem => nomatch mem)
                  (top.trans at_.symm) thread,
          out.tip, out.status, out.clean, out.block, out.exist, out.missing⟩)
  · refine .done ⟨here₁, fun r mem => failed.run.quiet r (List.mem_append_left _ mem),
      .inr (.inl ⟨table, J, k, v, B, s₁, c₁, by rw [eq], by rw [eq], ?_, failed.more, failed.moved,
        failed.few, failed.count, failed.view, failed.here, failed.block, failed.passing,
        failed.refused⟩)⟩
    exact was.leave (g := []) (failed.run.less (.refl _) (fun r mem => ⟨r, mem, .refl⟩) (by omega))
      (List.forall_mem_singleton.mpr inner) cover (List.nil_sublist _) (fun _ mem => nomatch mem)
        (fun _ mem => nomatch mem) top thread

end BtcLean.Impl.ISA.RV64.Chain
