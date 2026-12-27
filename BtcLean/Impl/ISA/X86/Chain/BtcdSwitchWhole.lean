import BtcLean.Impl.ISA.RV64.Chain.HoldFrame
import BtcLean.Impl.ISA.X86.Chain.BtcdSwitchCall
import BtcLean.Impl.ISA.X86.Chain.BtcdSwitchLoops

/-!
  # btcd's reorganizeChain, on x86-64

  Checked claims:
  * `leads_reorganize`: the function changes the best chain to the other branch. If a check
    fails, then it marks the nodes of the branch and returns an error.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (CoinState CoinView Constant Given IndexView back frame_nat
  listRanges)
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.RV64.Chain
open Wide Go

variable {G : Program} {V : IndexView} {C : CoinView} {S : Given} {H : HoldSite}
  {b f n : List (Word × Nat)} {s : BestStore} {t g sp D L link base fs t₁ o₁ f₁ : Word}
  {l : List BlockHeader} {ds ls vs ws : List Word} {xs ys F : List BtcLean.Block}
  {P : BtcLean.Block} {W : Word → Word} {c : CoinState} {depth d e T N : Nat} {q : Nat → Word}
  {o : Flags} {m : Memory}

/-- This bounds the cost of reorganizeChain for `a` blocks to detach and `b` blocks to attach. -/
def reorganizeCost (G : Program) (V : IndexView) (C : CoinView) (T N a b : Nat) : Nat :=
  checkCost G V C T N a b + loopCost G C T a b

/-- The function changes the best chain to the other branch. It does not change the ranges `b` of
its caller. -/
theorem leads_reorganize (rt : Runtime G) (blocks : BlockLibrary G) (lib : IndexLibrary G V)
    (coins : CoinLibrary G V C H.b) (undo : UndoLibrary G V C H.b g) (types : SwitchTypes S)
    (types' : BtcdTypes S) (logs : LogTypes S)
    (type : Constant S btcdAMD64SpentOutputTypeBase btcdAMD64SpentOutputType)
    (logger : InfoLogger G S 0xfb1620#64 t₁ o₁ f₁)
    (views : Linked G.p BtcdViewAMD64.image m) (starts : Linked G.p SwitchPart.image m)
    (parts : Linked G.p VerifyPart.image m) (code : Linked G.p C.code m)
    (locks : Linked G.p BtcdLockAMD64.image m) (states : Linked G.p BtcdIndexAMD64.image m)
    (run : HoldCall G V C S H f n s t l W c depth e q m) (at_ : H.sp = sp + 256#64)
    (split : d + 664 ≤ depth) (deep : G.deep + 512 ≤ d) (deep' : C.deep ≤ d)
    (use : Covered [(sp + 256#64, 32)] f) (leave : Covered b f)
    (far : ∀ r ∈ b, Away r [(sp + 256#64, 32)])
    (cover : ∀ r ∈ f, ∀ x, Hits r x → ∃ u ∈ [(sp + 256#64, 32)] ++ b, Hits u x)
    (spill : Owned (reads G.p) (writes G.p) 8 (sp + 256#64, 32))
    (ret : readLE m (sp + 256#64) 8 = link) (saved : q 5 = base) (a₀ : q 0 = H.b)
    (a₁ : q 3 = D) (a₂ : q 1 = L) (lists : SwitchLists G m D L ds ls vs ws)
    (kept : ∀ r ∈ listRanges D L ds ls, r ∈ b ++ H.kept)
    (plan : SwitchPlan G.base C S W s.status c t l vs ws xs ys F P)
    (store : StoreSite G S H.b g) (cache : Shown (reads G.p) 8 (H.b + 184#64, 8))
    (cache' : Within S.I (H.b + 184#64, 8)) (index : Shown (reads G.p) 8 (H.b + 160#64, 16))
    (size : s.dirty.card + ws.length ≤ N)
    (fits : c.count + 2 * (switchCount xs + switchCount ys) + P.size ≤ T)
    (cheap : reorganizeCost G V C T N vs.length ws.length ≤ e) :
    Leads G.p G.lib ⟨0x7a5d00#64, q, o, m, fs⟩ fun out => out.pc = link ∧ out.fsBase = fs ∧
      out.regs 5 = base ∧ HoldRegs G (H.sp + 8#64) out.regs ∧ (∀ r ∈ b, Same r m out.mem) ∧
      ((out.regs 0 = 0#64 ∧ out.regs 3 = 0#64 ∧ Passing C ys F ws.length ∧ ∃ x s' c' q',
        SwitchDone G V C S H ws f n s (raise W ws 2#64) c ys F depth T x s' c'
          (e - reorganizeCost G V C T N vs.length ws.length) q' out.mem) ∨
      (out.regs 0 = ruleErrorTable ∧ ∃ J k v B s' c' q', J.vs = vs ∧ J.ws = ws ∧
        VerifyFailed G V C S H J f n s t l W c xs ys F depth k v B s' c'
          (e - reorganizeCost G V C T N vs.length ws.length) q' out.mem) ∨
      out.regs 0 ≠ 0#64 ∧ out.regs 0 ≠ ruleErrorTable ∧ Passing C ys F ws.length ∧ ∃ J j x B s',
        J.vs = vs ∧ J.ws = ws ∧ SwitchMissing G V C S H J f n s (back S t vs.length)
          (raise W ws 2#64) ys F depth j x B s'
            (e - reorganizeCost G V C T N vs.length ws.length) out.mem) := by
  unfold reorganizeCost at cheap ⊢
  have was := run
  have inner : (sp + 256#64, 32) ∈ switchOpen sp := .tail _ (.head _)
  have top₀ := run.regs.top
  refine ((leads_switchCall (T := T) (N := N) rt blocks lib coins undo types views starts
    parts code locks states run at_ split deep deep' use leave far spill ret saved a₀ a₁ a₂
      lists kept plan store cache cache' index size (by omega) (by omega)).frozen G.keep).bind ?_
  clear run
  rintro ⟨at₁, q₁, g₁, heap₁, fs₁⟩ ⟨⟨J, s₁, c₁, e₁, eq, le,
    ⟨here₁, tls₁, frame₁, site, result, passed, b₁, b₂, b₃, b₄, b₅⟩ |
      ⟨here₁, tls₁, table, frame₁, regs, k, v, B, q', failed⟩⟩, frozen⟩
  · dsimp only at here₁ tls₁ frame₁ result passed b₁ b₂ b₃ b₄ b₅ frozen
    x_transport frozen
    subst here₁ tls₁
    have two : J.ws = ws := by rw [eq]
    have one : J.vs = vs := by rw [eq]
    have down : J.down = D := by rw [eq]
    have up : J.up = L := by rw [eq]
    subst one two down up
    have passing := passed.passing
    have low : Canonical link := ret ▸ at_ ▸ was.link
    refine (leads_switchLoops (H := H.inner sp b m) (T := T) (base := base) rt lib coins undo
      types types' logs type logger views starts code (by omega) (by omega) site plan passed
        result b₁ b₂ b₃ b₄ b₅ low fits (by omega)).mono ?_
    rintro ⟨at₂, q₂, g₂, heap₂, fs₂⟩ ⟨here₂, tls₂, fp, regs, out⟩
    dsimp only at here₂ tls₂ fp regs out ⊢
    have back₂ : HoldRegs G (H.sp + 8#64) q₂ := by
      rw [at_, BitVec.add_assoc]
      simp only [addLiterals]
      exact regs
    have same : Keeps savedGo q₂ q := by
      intro i mem
      simp only [savedGo, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl | rfl
      · exact fp.trans saved.symm
      · exact back₂.thread.trans was.regs.thread.symm
      · exact back₂.low.trans was.regs.low.symm
      · exact back₂.high.trans was.regs.high.symm
    refine ⟨here₂, tls₂, fp, back₂, ?_, ?_⟩
    · intro r mem
      rcases out with ⟨-, -, x, s', c', q', out⟩ | ⟨-, -, j, x, B, s', out⟩
      · exact out.run.quiet r (List.mem_append_left _ mem)
      · exact out.state.quiet r (List.mem_append_left _ mem)
    · rcases out with ⟨r₀, r₃, x, s', c', q', out⟩ | ⟨some, other, j, x, B, s', out⟩
      · refine .inl ⟨r₀, r₃, passing, x, s', c', q₂, was.leave (g := []) (out.run.less (.refl _)
          (fun r mem => ⟨r, List.mem_append_right _ mem, .refl⟩) (by omega))
            (List.forall_mem_singleton.mpr (List.mem_append_right (verifyArrays J) inner)) cover
              (List.nil_sublist _) (fun _ mem => nomatch mem) (fun _ mem => nomatch mem)
                (by rw [back₂.top, top₀]) same back₂.forward,
          out.tip, out.chain, out.stored, out.blocks, out.settled, out.status, out.clean, out.count,
          out.exist⟩
      · exact .inr (.inr ⟨some, other, passing, J.toVerifyPlace, j, x, B, s', rfl, rfl,
          was.toHoldState.leave (g := []) (out.state.less (.refl _)
            (fun r mem => ⟨r, List.mem_append_right _ mem, .refl⟩) (by omega))
              (List.forall_mem_singleton.mpr (List.mem_append_right (verifyArrays J) inner)) cover
                (List.nil_sublist _) (fun _ mem => nomatch mem) (fun _ mem => nomatch mem)
                  rfl rfl,
          out.tip, out.status, out.clean, out.block, out.exist, out.missing⟩)
  · dsimp only at here₁ tls₁ table frame₁ regs failed frozen
    refine .done ⟨here₁, tls₁, frame₁, regs, fun r mem => failed.run.quiet r
      (List.mem_append_left _ mem), .inr (.inl ⟨table, J, k, v, B, s₁, c₁, q₁, by rw [eq],
        by rw [eq], ?_, failed.more, failed.moved, failed.few, failed.count, failed.view,
        failed.here, failed.block, failed.passing, failed.refused⟩)⟩
    have same : Keeps savedGo q₁ q := by
      intro i mem
      simp only [savedGo, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl | rfl
      · exact frame₁.trans saved.symm
      · exact regs.thread.trans was.regs.thread.symm
      · exact regs.low.trans was.regs.low.symm
      · exact regs.high.trans was.regs.high.symm
    exact was.leave (g := []) (failed.run.less (.refl _) (fun r mem => ⟨r, mem, .refl⟩) (by omega))
      (List.forall_mem_singleton.mpr inner) cover (List.nil_sublist _) (fun _ mem => nomatch mem)
        (fun _ mem => nomatch mem) (by rw [regs.top, top₀]) same regs.forward

end BtcLean.Impl.ISA.X86.Chain
