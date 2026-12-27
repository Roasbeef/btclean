import BtcLean.Impl.ISA.X86.Chain.BtcdVerifyLoops
import BtcLean.Impl.ISA.X86.Chain.BtcdVerifyOpen

/-!
  # btcd's verifyReorganizationValidity on x86-64

  Checked claims:
  * `leads_verify`: the function checks the blocks of the other branch. It returns the loaded
    blocks and coins, or it marks the nodes of the branch and returns an error.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (CoinState CoinView Given IndexView listRanges)
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.RV64.Chain
open Wide Go

variable {G : Program} {V : IndexView} {C : CoinView} {S : Given} {H : HoldSite}
  {b f n : List (Word × Nat)} {s : BestStore} {t g sp D L fs : Word} {l : List BlockHeader}
  {back base : Word} {ds ls vs ws : List Word} {xs ys F : List BtcLean.Block} {P : BtcLean.Block}
    {W : Word → Word}
  {c : CoinState} {depth d e T N : Nat} {q : Nat → Word} {o : Flags} {m : Memory}

/-- The ranges of the three arrays. -/
abbrev verifyArrays (J : VerifyPlace) : List (Word × Nat) :=
  [(J.one, 8 * J.vs.length), (J.two, 24 * J.vs.length), (J.three, 8 * J.ws.length)]

/-- The function checks the blocks of the other branch. It does not change the ranges `b` of its
caller. -/
theorem leads_verify (rt : Runtime G) (blocks : BlockLibrary G) (lib : IndexLibrary G V)
    (coins : CoinLibrary G V C H.b) (undo : UndoLibrary G V C H.b g) (types : SwitchTypes S)
    (views : Linked G.p BtcdViewAMD64.image m)
    (parts : Linked G.p VerifyPart.image m) (code : Linked G.p C.code m)
    (locks : Linked G.p BtcdLockAMD64.image m) (states : Linked G.p BtcdIndexAMD64.image m)
    (run : HoldCall G V C S H f n s t l W c depth e q m) (at_ : H.sp = sp + 408#64)
    (split : d + 408 ≤ depth) (deep : G.deep + 512 ≤ d) (deep' : C.deep ≤ d)
    (use : Covered [(sp + 408#64, 48)] f) (leave : Covered b f)
    (far : ∀ r ∈ b, Away r [(sp + 408#64, 48)])
    (cover : ∀ r ∈ f, ∀ x, Hits r x → ∃ u ∈ [(sp + 408#64, 48)] ++ b, Hits u x)
    (spill : Owned (reads G.p) (writes G.p) 8 (sp + 408#64, 48))
    (link : readLE m (sp + 408#64) 8 = back) (saved : q 5 = base) (a₀ : q 0 = H.b) (a₁ : q 3 = D)
    (a₂ : q 1 = L)
    (lists : SwitchLists G m D L ds ls vs ws)
    (kept : ∀ r ∈ listRanges D L ds ls, r ∈ b ++ H.kept)
    (plan : SwitchPlan G.base C S W s.status c t l vs ws xs ys F P)
    (store : StoreSite G S H.b g) (cache : Shown (reads G.p) 8 (H.b + 184#64, 8))
    (cache' : Within S.I (H.b + 184#64, 8)) (index : Shown (reads G.p) 8 (H.b + 160#64, 16))
    (size : s.dirty.card + ws.length ≤ N) (fits : c.count + switchCount xs + switchCount ys ≤ T)
    (cheap : openCost G vs.length ws.length + verifyCost G V C T N vs.length ws.length ≤ e) :
    Leads G.p G.lib ⟨0x7a63c0#64, q, o, m, fs⟩ fun out => out.pc = back ∧
      out.fsBase = fs ∧ out.regs 5 = base ∧ (∀ r ∈ b, Same r m out.mem) ∧
      ∃ J s' c' e', J = ⟨⟨D, L, ds, ls, vs, ws, J.one, J.two, J.three, back⟩, base⟩ ∧
        e ≤ e' + (openCost G vs.length ws.length + verifyCost G V C T N vs.length ws.length) ∧
        ((VerifyResult J out.regs out.mem ∧ VerifyPassed G V C S H J (verifyArrays J ++ f)
            (verifyArrays J ++ n) s t l W c xs ys F depth s' c' e' out.regs out.mem ∧
          ∀ r ∈ verifyArrays J, Owned (reads G.p) (writes G.p) 8 r) ∨
        readLE out.mem (sp + 416#64) 8 = ruleErrorTable ∧
          ∃ k v B, VerifyFailed G V C S H J f n s t l W c xs ys F depth k
          v B s' c' e' out.regs out.mem) := by
  have was := run
  have low : Canonical back := by
    rw [← link, ← at_]
    exact run.link
  refine ((leads_verifyOpen rt blocks lib coins types views parts run at_ split deep
    use leave far spill link saved a₀ a₁ a₂ lists kept plan store cache cache' index
      (by omega)).frozen
      G.keep).bind ?_
  clear run
  rintro ⟨at₁, q₁, g₁, heap₁, fs₁⟩ ⟨⟨here₁, tls₁, one, two, three, cs, p, site, head, run, slots⟩,
    frozen⟩
  dsimp only at here₁ tls₁ head run slots frozen
  x_transport frozen
  subst here₁ tls₁
  have some : ws ≠ [] := fun nil => by
    obtain ⟨w, x, next, -⟩ := plan.next
    rw [nil] at next
    cases next
  refine (leads_verifyLoops (H := H.inner sp b m) (T := T) (N := N) rt blocks lib coins undo types
    parts code locks states deep deep' site slots run plan.down plan.up plan.chain some head
    plan.start plan.settled ?_ plan.known plan.valid size low fits (by dsimp only; omega)).mono ?_
  · dsimp only
    rw [plan.chain]
  rintro ⟨at₂, q₂, g₂, heap₂, fs₂⟩ ⟨here₂, tls₂, exit, s', c', q', out⟩
  dsimp only at here₂ tls₂ exit out
  have top : q₂ 4 = q 4 + 8#64 := by
    rw [exit.top, was.regs.top, at_, BitVec.add_assoc]
    rfl
  have same : Keeps savedGo q₂ q := by
    intro i mem
    simp only [savedGo, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl
    · exact exit.base.trans saved.symm
    · exact exit.thread.trans was.regs.thread.symm
    · exact exit.low.trans was.regs.low.symm
    · exact exit.high.trans was.regs.high.symm
  refine ⟨here₂, tls₂, exit.base, ?_, ⟨⟨D, L, ds, ls, vs, ws, one, two, three, back⟩, base⟩, s', c',
    e - openCost G vs.length ws.length - verifyCost G V C T N vs.length ws.length, rfl,
      by omega, out.imp ?_ ?_⟩
  · intro r mem
    rcases out with ⟨-, out⟩ | ⟨-, k, v, B, out⟩
    · exact out.run.quiet r (List.mem_append_left _ mem)
    · exact out.run.quiet r (List.mem_append_left _ mem)
  · rintro ⟨result, run, more, moved, few, count, passing, old, new⟩
    have apart := run.apart
    refine ⟨result, ⟨was.leave (run.less (.refl _) (n' := verifyArrays ⟨⟨D, L, ds, ls, vs, ws,
      one, two, three, back⟩, base⟩ ++ n) ?_ le_rfl) ?_ cover ?_ ?_ ?_ top same exit.forward,
      ⟨more.chain, more.stored, more.ahead, more.blocks, more.spent⟩,
      ⟨moved.array, moved.room, moved.status⟩, few, count, passing, old, new⟩, ?_⟩
    · exact fun r mem => ⟨r, by simpa [or_assoc, or_comm, or_left_comm] using mem, .refl⟩
    · exact List.forall_mem_singleton.mpr (.tail _ (.head _))
    · exact (List.sublist_cons_self _ _).trans (List.sublist_cons_self _ _)
    · exact fun r mem => List.mem_append_left _ mem
    · refine List.forall_mem_cons.mpr ⟨?_, List.forall_mem_cons.mpr ⟨?_,
        List.forall_mem_singleton.mpr ?_⟩⟩ <;> region
    · exact List.forall_mem_cons.mpr ⟨site.one, List.forall_mem_cons.mpr ⟨site.two,
        List.forall_mem_singleton.mpr site.three⟩⟩
  · rintro ⟨table, k, v, B, run, more, moved, few, count, view, here, block, passing, refused⟩
    exact ⟨table, k, v, B, was.leave (g := []) (run.less (.refl _) (fun r mem =>
      ⟨r, .tail _ (.tail _ (.tail _ mem)), .refl⟩) le_rfl)
        (List.forall_mem_singleton.mpr (.tail _ (.head _))) cover (List.nil_sublist _)
        (fun _ mem => nomatch mem) (fun _ mem => nomatch mem) top same exit.forward,
      ⟨more.chain, more.stored, more.ahead, more.blocks, more.spent⟩,
      ⟨moved.array, moved.room, moved.status⟩, few, count, view, here, block, passing, refused⟩

end BtcLean.Impl.ISA.X86.Chain
