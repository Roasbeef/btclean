import BtcLean.Impl.ISA.RV64.Chain.BtcdSwitchDone
import BtcLean.Impl.ISA.RV64.Chain.BtcdSwitchFork
import BtcLean.Impl.ISA.RV64.Chain.BtcdSwitchView
import BtcLean.Impl.ISA.RV64.Chain.BtcdVerifyNone
import BtcLean.Impl.ISA.RV64.Chain.HoldFrame

/-!
  # btcd's reorganizeChain without a block

  The function getReorganizeNodes returns two empty lists if a block of the other branch is
  known to be invalid.

  Checked claims:
  * `leads_reorganizeNone`: for two empty lists the function returns without an error, and the
    best chain stays.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {V : IndexView} {C : CoinView} {S : Given} {H : HoldSite}
  {b f n : List (Word × Nat)} {s : BestStore} {t g sp D L t₁ o₁ f₁ : Word} {l : List BlockHeader}
  {W : Word → Word} {c : CoinState} {depth d e : Nat} {q : Nat → Word} {m : Memory}

set_option maxRecDepth 65536 in
/-- For two empty lists the best chain stays. -/
theorem leads_reorganizeNone (rt : Runtime G) (lib : IndexLibrary G V)
    (coins : CoinLibrary G V C H.b) (types : SwitchTypes S) (types' : BtcdTypes S)
    (logs : LogTypes S) (logger : InfoLogger G S 0xa87720#64 t₁ o₁ f₁)
    (jumps : Linked G.p BtcdJumpsRV64.image m) (views : Linked G.p BtcdViewRV64.image m)
    (starts : Linked G.p SwitchPart.image m) (parts : Linked G.p VerifyPart.image m)
    (states : Linked G.p BtcdIndexRV64.image m)
    (run : HoldRun G V C S H f n s t l W c depth e q m) (at_ : H.sp = sp + 248#64)
    (split : d + 248 ≤ depth) (deep : G.deep + 512 ≤ d)
    (use : Covered [(sp + 256#64, 24)] f) (leave : Covered b f)
    (far : ∀ r ∈ b, Away r [(sp + 256#64, 24)])
    (cover : ∀ r ∈ f, ∀ x, Hits r x → ∃ u ∈ [(sp + 256#64, 24)] ++ b, Hits u x)
    (spill : Owned G.p.readable G.p.writable 8 (sp + 256#64, 24))
    (even : (q 1).toNat % 2 = 0) (a₀ : q 10 = H.b) (a₁ : q 11 = D) (a₂ : q 12 = L)
    (lists : SwitchLists G m D L [] [] [] [])
    (kept : ∀ r ∈ listRanges D L [] [], r ∈ b ++ H.kept)
    (tip : l = (C.after c.chain).headers) (settled : c.ahead = none)
    (store : StoreSite G S H.b g) (cache : Shown G.p.readable 8 (H.b + 184#64, 8))
    (cache' : Within S.I (H.b + 184#64, 8)) (cheap : 13 * G.fee ≤ e) :
    Leads G.p G.lib ⟨0x2dfc90#64, q, m⟩ fun o => o.pc = q 1 ∧ o.regs 10 = 0#64 ∧
      o.regs 11 = 0#64 ∧ (∀ r ∈ b, Same r m o.mem) ∧ ∃ cs,
        HoldRun G V C S H f n { s with coins := cs } t l W { c with view := none, inputs := none }
          depth (e - 13 * G.fee) o.regs o.mem := by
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
  replace run := run.enter (d := d) (a := [(sp + 256#64, 24)])
    (q' := Btcd.RiscV.put q 2 sp) sub (by omega) (by decide) use (List.pairwise_singleton _ _)
      leave far rfl thread
  simp only [BitVec.add_assoc, addLiterals] at bound
  hold_facts
  clear top
  go_run
  rw [ite_eq_left bound]
  go_run
  hold_call (run.scratch lib coins ?_ ?_ ?_).call (z := holdArgs sp) lib coins (k := 0) ?_
    (leads_verifyEmpty (S := S) (back := 0x2dfcc4#64) parts ?_ ?_ ?_ ?_ (lists.same ?_)) ?_ ?_ ?_
    with [q₁, heap] result
  · refine (run.scratch lib coins (by hold_side) rfl rfl).now.ready .refl ?_ rfl thread ?_ ?_ ?_
      (by omega) (Nat.zero_le _) ?_
    · exact (by decide : (0x2dfcc4#64).toNat % 2 = 0)
    · exact List.forall_mem_singleton.mpr ⟨_, .tail _ (.tail _ (.tail _ (.head _))), by region⟩
    · exact List.forall_mem_singleton.mpr ⟨_, .tail _ (.tail _ (.tail _ (.head _))), by region⟩
    · exact fun r mem => ⟨r, List.mem_append_right _ (kept r mem), .refl⟩
    · refine ⟨fun r mem => ?_, trivial⟩
      exact fun x hit other => run.clear r (kept r mem) _ (.tail _ (.tail _ (.tail _ (.head _)))) x
        other ((show Part (sp + 8#64, 24) (sp, 248) by region) x hit)
  · intro r mem
    exact (run.scratch lib coins (by hold_side) rfl rfl).quiet r (kept r mem)
  · intro q₂ heap spares _
    exact ⟨run.index.lock.same (by region), by
      simp only [readMemory]
      exact run.index.free⟩
  have empty (r : Word × Nat) (void : r.2 = 0) : Part r (sp, 248) := fun x hit => by
    unfold Hits at hit
    omega
  have void (a : Word) (r : Word × Nat) : Apart (a, 0) r := fun x hit => by
    unfold Hits at hit
    omega
  have own (a : Word) (even : a.toNat % 8 = 0) : Owned G.p.readable G.p.writable 8 (a, 0) :=
    ⟨⟨even, a.isLt.le, fun _ lt => absurd lt (Nat.not_lt_zero _)⟩,
      a.isLt.le, fun _ lt => absurd lt (Nat.not_lt_zero _)⟩
  have site : SwitchSite G S (H.inner sp b m) g (noPlace D L 0x2dfcc4#64) :=
    ⟨store, cache, cache', high, frame, spill, own _ rfl, own _ rfl, own _ rfl,
      Nat.zero_le _, Nat.zero_le _, lists, kept⟩
  replace run := run.cover (f' := switchFrame sp (noPlace D L 0x2dfcc4#64)) (fun r mem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl
    · exact ⟨_, .head _, empty _ rfl⟩
    · exact ⟨_, .head _, empty _ rfl⟩
    · exact ⟨_, .head _, empty _ rfl⟩
    · exact ⟨_, .head _, .refl⟩
    · exact ⟨_, .tail _ (.head _), .refl⟩) (.cons (fun r _ => void _ r) (.cons (fun r _ => void _ r)
      (.cons (fun r _ => void _ r) (by
        have := List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp
          run.apart).2).2
        exact this.2))))
  refine ((leads_switchView (H := H.inner sp b m) (back := q 1) rt lib coins types jumps states
    views starts deep site result run (by simp only [readMemory]) (by simp only [readMemory])
      (by simp only [readMemory]) (by simp only [readMemory]) tip settled (by omega)).frozen
        G.keep).bind ?_
  clear run
  rintro ⟨at₁, q₂, heap₂⟩ ⟨⟨here₁, cs, p, head, slots, run, -⟩, frozen⟩
  dsimp only at here₁ head slots run frozen
  rv_transport frozen
  subst here₁
  refine ((leads_switchNoFork (H := H.inner sp b m) lib coins starts site slots run rfl head).frozen
    G.keep).bind ?_
  clear run slots head
  rintro ⟨at₁, q₂, heap₂⟩ ⟨⟨here₁, head, run, slots, slot⟩, frozen⟩
  dsimp only at here₁ head slots run slot frozen
  rv_transport frozen
  subst here₁
  obtain ⟨y, a, eq⟩ := List.exists_cons_of_ne_nil run.index.some
  have old := run.index.view.chain
  rw [eq] at old
  refine (leads_switchDone (H := H.inner sp b m) (y₃ := y) rt lib coins types' logs logger jumps
    starts deep site slots run head slot (fun no => absurd rfl no) old (by rw [eq]; rfl) even
      (by omega)).mono ?_
  rintro o ⟨here, r₁₀, r₁₁, top, thread, q', run⟩
  refine ⟨here, r₁₀, r₁₁, fun r mem => run.quiet r (List.mem_append_left _ mem), cs, ?_⟩
  refine was.leave (g := []) ((run.forget (c' := { c with view := none, inputs := none }) coins rfl
    rfl (fun _ _ _ => id) (fun _ _ => id) (.inr ⟨rfl, rfl⟩) rfl rfl).less (.refl _)
      (fun r mem => ⟨r, mem, .refl⟩) (by omega)) ?_ cover (List.nil_sublist _)
        (fun _ mem => nomatch mem) (fun _ mem => nomatch mem) (top.trans at_.symm) thread
  exact List.forall_mem_singleton.mpr (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))

end BtcLean.Impl.ISA.RV64.Chain
