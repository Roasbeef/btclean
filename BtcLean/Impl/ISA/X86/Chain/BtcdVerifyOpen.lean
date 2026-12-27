import BtcLean.Impl.ISA.X86.Chain.BtcdVerifyRoom
import BtcLean.Impl.ISA.X86.Chain.BtcdVerifyStart
import BtcLean.Impl.ISA.X86.Chain.BtcdVerifyView
import BtcLean.Impl.ISA.RV64.Chain.SwitchPlan

/-!
  # btcd's verifyReorganizationValidity before its loops on x86-64

  Checked claims:
  * `leads_verifyOpen`: the function compares the two branches with the best chain. Then it
    allocates its arrays and creates a view.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (CoinState CoinView Given IndexView Stack listRanges)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.RV64.Chain
open Wide Go

variable {G : Program} {V : IndexView} {C : CoinView} {S : Given} {H : HoldSite}
  {b f n : List (Word × Nat)} {s : BestStore} {t g sp D L fs : Word} {l : List BlockHeader}
  {back base : Word} {ds ls vs ws : List Word} {xs ys F : List BtcLean.Block} {P : BtcLean.Block} {W : Word → Word}
  {c : CoinState} {depth d e : Nat} {q : Nat → Word} {o : Flags} {m : Memory}

/-- This bounds the cost of the part before the loops for `a` blocks to detach and `b` blocks to
attach. -/
def openCost (G : Program) (a b : Nat) : Nat := 5 * G.fee + 64 * a + 16 * b

/-- The function compares the two branches with the best chain. Then it allocates its arrays
and creates a view. -/
theorem leads_verifyOpen (rt : Runtime G) (blocks : BlockLibrary G) (lib : IndexLibrary G V)
    (coins : CoinLibrary G V C H.b) (types : SwitchTypes S)
    (views : Linked G.p BtcdViewAMD64.image m)
    (parts : Linked G.p VerifyPart.image m) (states : Linked G.p BtcdIndexAMD64.image m)
    (run : HoldCall G V C S H f n s t l W c depth e q m) (at_ : H.sp = sp + 408#64)
    (split : d + 408 ≤ depth) (deep : G.deep + 512 ≤ d) (use : Covered [(sp + 408#64, 48)] f)
    (leave : Covered b f) (far : ∀ r ∈ b, Away r [(sp + 408#64, 48)])
    (spill : Owned (reads G.p) (writes G.p) 8 (sp + 408#64, 48))
    (link : readLE m (sp + 408#64) 8 = back) (saved : q 5 = base) (a₀ : q 0 = H.b) (a₁ : q 3 = D) (a₂ : q 1 = L)
    (lists : SwitchLists G m D L ds ls vs ws)
    (kept : ∀ r ∈ listRanges D L ds ls, r ∈ b ++ H.kept)
    (plan : SwitchPlan G.base C S W s.status c t l vs ws xs ys F P)
    (store : StoreSite G S H.b g) (cache : Shown (reads G.p) 8 (H.b + 184#64, 8))
    (cache' : Within S.I (H.b + 184#64, 8)) (index : Shown (reads G.p) 8 (H.b + 160#64, 16))
    (cheap : openCost G vs.length ws.length ≤ e) :
    Leads G.p G.lib ⟨0x7a63c0#64, q, o, m, fs⟩ fun out => out.pc = 0x7a67c7#64 ∧ out.fsBase = fs ∧
      ∃ one two three cs p,
      VerifySite G S (H.inner sp b m) g ⟨⟨D, L, ds, ls, vs, ws, one, two, three, back⟩, base⟩ ∧
      DetachHead ⟨⟨D, L, ds, ls, vs, ws, one, two, three, back⟩, base⟩ 0 out.regs ∧
      HoldRun G V C S (H.inner sp b m)
        (verifyFrame sp ⟨⟨D, L, ds, ls, vs, ws, one, two, three, back⟩, base⟩)
        ((three, 8 * ws.length) :: (two, 24 * vs.length) :: (one, 8 * vs.length) :: n)
        { s with coins := cs } t l W { c with view := some (p, c.chain), inputs := none } d
        (e - openCost G vs.length ws.length) out.regs out.mem ∧
      VerifySlots sp H.b p ⟨⟨D, L, ds, ls, vs, ws, one, two, three, back⟩, base⟩ out.mem := by
  unfold openCost at cheap ⊢
  have few := plan.few
  have few' := plan.few'
  have sub : sp = H.sp - BitVec.ofNat 64 408 := by rw [at_]; bv_omega
  have frame : Owned (reads G.p) (writes G.p) _ _ :=
    run.now.stack.owned (n := 408) (by omega) (by decide)
  rw [← sub] at frame
  have high : sp.toNat + 408 ≤ G.top := by
    have low : G.heap.floor + depth ≤ H.sp.toNat := run.now.stack.low
    have top : H.sp.toNat ≤ G.top := run.now.stack.high
    rw [sub, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  obtain ⟨v₀, first, tip⟩ := plan.first
  obtain ⟨v₁, x₁, last, low⟩ := plan.last
  obtain ⟨w₀, x₂, next, up⟩ := plan.next
  obtain ⟨y, r, eq⟩ := List.exists_cons_of_length_eq_add_one (after_length C F)
  rw [eq] at low up
  refine ((leads_verifyTip blocks lib coins views parts run at_ split deep use leave far spill
    link saved a₀ a₁ a₂ lists kept (by omega) first tip).frozen G.keep).bind ?_
  rintro ⟨at₁, q₁, g₁, heap₁, fs₁⟩ ⟨⟨here₁, tls₁, head, run, slots⟩, frozen⟩
  dsimp only at here₁ tls₁ head run slots frozen
  x_transport frozen
  subst here₁ tls₁
  refine ((leads_verifyFork (H := H.inner sp b m) blocks lib coins parts deep run slots frame
    spill lists kept (by omega) (by omega) head last low next up).frozen G.keep).bind ?_
  clear run slots head
  rintro ⟨at₂, q₂, g₂, heap₂, fs₂⟩ ⟨⟨here₂, tls₂, head, run, slots⟩, frozen⟩
  dsimp only at here₂ tls₂ head run slots frozen
  x_transport frozen
  subst here₂ tls₂
  refine ((leads_verifyRoom (H := H.inner sp b m) rt lib coins types parts deep run slots
    frame spill lists kept few few' head (by omega)).frozen G.keep).bind ?_
  clear run slots head
  rintro ⟨at₃, q₃, g₃, heap₃, fs₃⟩ ⟨⟨here₃, tls₃, one, two, three, run, slots, rooms, own₁, own₂, own₃⟩, frozen⟩
  dsimp only at here₃ tls₃ run slots rooms frozen
  x_transport frozen
  subst here₃ tls₃
  have site : VerifySite G S (H.inner sp b m) g ⟨⟨D, L, ds, ls, vs, ws, one, two, three, back⟩, base⟩ :=
    ⟨store, cache, cache', index, high, frame, spill, own₁, own₂, own₃, few, few', lists, kept⟩
  have some : vs ≠ [] := fun nil => by rw [nil] at first; cases first
  refine (leads_verifyView (H := H.inner sp b m) rt lib coins types states parts deep site
    some run slots rooms plan.tip plan.settled (by omega)).mono ?_
  rintro ⟨at₄, q₄, g₄, heap₄, fs₄⟩ ⟨here₄, tls₄, head, cs, p, run, slots⟩
  exact ⟨here₄, tls₄, one, two, three, cs, p, site, head, run.less (.refl _)
    (fun r mem => ⟨r, mem, .refl⟩) (by omega), slots⟩

end BtcLean.Impl.ISA.X86.Chain
