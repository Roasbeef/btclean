import BtcLean.Impl.ISA.X86.Chain.BtcdVerifyFetch
import BtcLean.Impl.ISA.X86.Chain.BtcdVerifyLoad
import BtcLean.Impl.ISA.X86.Chain.BtcdVerifySpent
import BtcLean.Impl.ISA.X86.Chain.BtcdVerifyUndo
import BtcLean.Impl.ISA.RV64.Chain.DetachRows
import BtcLean.Impl.ISA.RV64.Chain.MoreLoaded

/-!
  # btcd's verifyReorganizationValidity walks over the blocks to detach on x86-64

  Checked claims:
  * `leads_verifyDetachStep`: one iteration of the loop.
  * `leads_detachLoop`: the loop loads all blocks and their spent coins. Behind it, the view
    shows the coins at the fork.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (CoinState CoinView Given IndexView same_trans)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.RV64.Chain
open Wide Go

variable {G : Program} {V : IndexView} {C : CoinView} {S : Given} {H : HoldSite} {J : VerifyPlace}
  {n : List (Word × Nat)} {s : BestStore} {t v p g fs : Word} {l : List BlockHeader}
  {W : Word → Word} {c : CoinState} {depth e k T : Nat} {q : Nat → Word} {o : Flags} {m : Memory}
  {B : BtcLean.Block} {xs F : List BtcLean.Block}

/-- The cost for one block to detach. -/
def detachCost (G : Program) (C : CoinView) (T : Nat) : Nat := 5 * C.cost T + 5 * G.fee

/-- One iteration loads a block and removes it from the view. -/
theorem leads_verifyDetachStep (rt : Runtime G) (blocks : BlockLibrary G) (lib : IndexLibrary G V)
    (coins : CoinLibrary G V C H.b) (undo : UndoLibrary G V C H.b g) (types : SwitchTypes S)
    (parts : Linked G.p VerifyPart.image m)
    (code : Linked G.p C.code m) (deep : G.deep + 512 ≤ depth) (deep' : C.deep ≤ depth)
    (site : VerifySite G S H g J) (slots : VerifySlots H.sp H.b p J m)
    (run : HoldRun G V C S H (verifyFrame H.sp J) n s t l W c depth e q m)
    (here : J.vs[k]? = some v) (at_ : xs[k]? = some B)
    (block : SwitchBlock G.base C S c.stored v B (xs.drop (k + 1) ++ F)) (member : B ∈ c.chain)
    (head : DetachHead J k q) (rows : DetachRows J.toVerifyPlace xs F c m k)
    (settled : c.ahead = none)
    (view : c.view = some (p, xs.drop k ++ F)) (fits : c.count + 5 * B.size ≤ T)
    (cheap : detachCost G C T ≤ e) :
    Leads G.p G.lib ⟨0x7a67c7#64, q, o, m, fs⟩ fun out => out.pc = 0x7a67c7#64 ∧ out.fsBase = fs ∧
      DetachHead J (k + 1) out.regs ∧ ∃ cs c', MoreLoaded c c' ∧ c'.count ≤ c.count + 5 * B.size ∧
        c'.view = some (p, xs.drop (k + 1) ++ F) ∧ HoldRun G V C S H (verifyFrame H.sp J) n
          { s with coins := cs } t l W c' depth (e - detachCost G C T) out.regs out.mem ∧
        VerifySlots H.sp H.b p J out.mem ∧ DetachRows J.toVerifyPlace xs F c' out.mem (k + 1) := by
  unfold detachCost at cheap ⊢
  have lt : k < J.vs.length := (List.getElem?_eq_some_iff.mp here).1
  have few := site.few
  have split : xs.drop k = B :: xs.drop (k + 1) := by
    obtain ⟨low, rfl⟩ := List.getElem?_eq_some_iff.mp at_
    exact List.drop_eq_getElem_cons low
  refine ((leads_verifyLoad rt lib coins undo types parts code deep deep' site slots run here
    block head (T := T) (by omega) (by omega)).frozen G.keep).bind ?_
  clear run slots head
  rintro ⟨at₁, q₁, g₁, heap₁, fs₁⟩ ⟨⟨here₁, tls₁, x, z, w, cs₁, j₁, le₁, run, slots, loop, cells,
    own₄, own₅,
    one₁, two₁⟩, frozen⟩
  dsimp only at here₁ tls₁ run slots loop cells one₁ two₁ frozen
  x_transport frozen
  subst here₁ tls₁
  refine ((leads_verifyFetch (B := B) (i := (xs.drop (k + 1) ++ F).length + 1) (T := T) rt blocks
    lib coins undo parts code deep deep' site slots loop cells own₄ own₅ run block
    (.inr ⟨rfl, rfl, rfl⟩) settled view (by dsimp only; omega) (by omega)).frozen G.keep).bind ?_
  clear run slots loop cells
  rintro ⟨at₂, q₂, g₂, heap₂, fs₂⟩ ⟨⟨here₂, tls₂, cs₂, j₂, le₂, run, slots, loop, cells, one₂,
    two₂⟩, frozen⟩
  dsimp only at here₂ tls₂ run slots loop cells one₂ two₂ frozen le₂
  x_transport frozen
  subst here₂ tls₂
  refine ((leads_verifySpent (B := B) (i := (xs.drop (k + 1) ++ F).length + 1) (T := T) rt lib
    coins undo types parts code deep deep' site slots loop cells own₄ own₅ run
    (.inr ⟨rfl, rfl, rfl⟩) member (by dsimp only; omega) (by omega)).frozen G.keep).bind ?_
  clear run slots loop cells
  rintro ⟨at₃, q₃, g₃, heap₃, fs₃⟩ ⟨⟨here₃, tls₃, u, a, b, cs₃, j₃, le₃, run, slots, loop, cells,
    own₆, place₆,
    data, size, one₃, two₃⟩, frozen⟩
  dsimp only at here₃ tls₃ run slots loop cells one₃ two₃ frozen le₃ place₆ data size
  x_transport frozen
  subst here₃ tls₃
  refine (leads_verifyUndo (B := B) (vs := xs.drop (k + 1) ++ F) (T := T) rt lib coins undo
    parts code deep deep' site slots loop cells own₄ own₅ own₆ place₆ data size run here
    (.inr ⟨rfl, rfl, rfl⟩) (.inr ⟨rfl, rfl⟩) settled ?_ rfl block.passes (by dsimp only; omega)
    (by omega)).mono ?_
  · dsimp only
    rw [view, split, List.cons_append]
  clear run slots loop cells
  rintro ⟨at₄, q₄, g₄, heap₄, fs₄⟩ ⟨here₄, tls₄, head, cs₄, j₄, le₄, run, slots, one₄, value, two₄,
    data', size'⟩
  dsimp only at here₄ tls₄ head run slots one₄ value two₄ data' size' le₄
  refine ⟨here₄, tls₄, head, cs₄, _, ?_, ?_, rfl, run.less (.refl _) (fun r mem => ⟨r, mem, .refl⟩)
    (by omega), slots, ?_⟩
  · exact ⟨rfl, rfl, rfl, fun x B n one => .inl one, fun x B one => .inl one⟩
  · dsimp only
    omega
  · exact (rows.same lt.le (same_trans one₁ (same_trans one₂ one₃))
      (same_trans two₁ (same_trans two₂ two₃)) (fun _ _ _ one => one) fun _ _ one => one).push lt
        few at_ one₄ value two₄ data' size' (fun x B n one => .inl one) (fun x B one => .inl one)
          (.inr ⟨rfl, rfl, rfl⟩) (.inr ⟨rfl, rfl⟩)

/-- The loop, from any of its iterations. -/
private theorem leads_detachFrom (rt : Runtime G) (blocks : BlockLibrary G)
    (lib : IndexLibrary G V) (coins : CoinLibrary G V C H.b) (undo : UndoLibrary G V C H.b g)
    (types : SwitchTypes S) (deep : G.deep + 512 ≤ depth) (deep' : C.deep ≤ depth)
    (site : VerifySite G S H g J) (down : Downward G.base C S c.stored J.vs xs F)
    (chain : c.chain = xs ++ F) (settled : c.ahead = none) (left : Nat) :
    ∀ (k : Nat) (cs : List (Word × Nat)) (c' : CoinState) (e : Nat) (q : Nat → Word) (o : Flags)
      (m : Memory) (fs : Word),
      left + k = J.vs.length →
      Linked G.p VerifyPart.image m → Linked G.p C.code m → VerifySlots H.sp H.b p J m →
      HoldRun G V C S H (verifyFrame H.sp J) n { s with coins := cs } t l W c' depth e q m →
      DetachHead J k q → DetachRows J.toVerifyPlace xs F c' m k → MoreLoaded c c' →
      c'.view = some (p, xs.drop k ++ F) → c'.count + switchCount (xs.drop k) ≤ T →
      left * detachCost G C T ≤ e →
      Leads G.p G.lib ⟨0x7a67c7#64, q, o, m, fs⟩ fun out => out.pc = 0x7a67c7#64 ∧ out.fsBase = fs ∧
        DetachHead J J.vs.length out.regs ∧ ∃ cs c'', MoreLoaded c c'' ∧
          c''.count ≤ c'.count + switchCount (xs.drop k) ∧ c''.view = some (p, F) ∧
          HoldRun G V C S H (verifyFrame H.sp J) n { s with coins := cs } t l W c'' depth
            (e - left * detachCost G C T) out.regs out.mem ∧
          VerifySlots H.sp H.b p J out.mem ∧ DetachRows J.toVerifyPlace xs F c'' out.mem J.vs.length
            := by
  induction left with
  | zero =>
    intro k cs c' e q o m fs eq _ _ slots run head rows more view _ _
    obtain rfl : k = J.vs.length := by omega
    refine .done ⟨rfl, rfl, head, cs, c', more, by omega, ?_, ?_, slots, rows⟩
    · rw [view, List.drop_eq_nil_of_le down.1.ge, List.nil_append]
    · exact run.less (.refl _) (fun r mem => ⟨r, mem, .refl⟩) (by omega)
  | succ left ih =>
    intro k cs c' e q o m fs eq parts code slots run head rows more view fits cheap
    have lt : k < J.vs.length := by omega
    have lt' : k < xs.length := down.1 ▸ lt
    have here : J.vs[k]? = some J.vs[k] := List.getElem?_eq_getElem lt
    have at_ : xs[k]? = some xs[k] := List.getElem?_eq_getElem lt'
    have sum : switchCount (xs.drop k) = 5 * xs[k].size + switchCount (xs.drop (k + 1)) := by
      rw [List.drop_eq_getElem_cons lt']
      simp only [switchCount, List.map_cons, List.sum_cons]
    rw [Nat.succ_mul] at cheap ⊢
    refine ((leads_verifyDetachStep (T := T) rt blocks lib coins undo types parts code deep
      deep' site slots run here at_ (more.stored ▸ down.2 k _ _ here at_)
      (by rw [more.chain, chain]; exact List.mem_append_left _ (List.getElem_mem lt')) head rows
      (more.ahead.trans settled) view (by omega) (by omega)).frozen G.keep).bind ?_
    clear run slots head rows
    rintro ⟨at₁, q₁, g₁, heap₁, fs₁⟩ ⟨⟨here₁, tls₁, head, cs₁, c₁, more₁, count, view₁, run, slots,
      rows⟩, frozen⟩
    dsimp only at here₁ tls₁ head run slots rows frozen
    x_transport frozen
    subst here₁ tls₁
    refine (ih (k + 1) cs₁ c₁ _ q₁ g₁ heap₁ _ (by omega) parts code slots run head rows
      (more.trans more₁) view₁ (by omega) (by omega)).mono ?_
    rintro out ⟨here, tls, head, cs₂, c₂, more₂, count₂, view₂, run, slots, rows⟩
    exact ⟨here, tls, head, cs₂, c₂, more₂, by omega, view₂,
      run.less (.refl _) (fun r mem => ⟨r, mem, .refl⟩) (by omega), slots, rows⟩

/-- The loop loads all blocks to detach and their spent coins, and the view goes back to the
fork. -/
theorem leads_detachLoop (rt : Runtime G) (blocks : BlockLibrary G) (lib : IndexLibrary G V)
    (coins : CoinLibrary G V C H.b) (undo : UndoLibrary G V C H.b g) (types : SwitchTypes S)
    (parts : Linked G.p VerifyPart.image m)
    (code : Linked G.p C.code m) (deep : G.deep + 512 ≤ depth) (deep' : C.deep ≤ depth)
    (site : VerifySite G S H g J) (slots : VerifySlots H.sp H.b p J m)
    (run : HoldRun G V C S H (verifyFrame H.sp J) n s t l W c depth e q m)
    (down : Downward G.base C S c.stored J.vs xs F) (chain : c.chain = xs ++ F)
    (head : DetachHead J 0 q) (settled : c.ahead = none) (view : c.view = some (p, xs ++ F))
    (fits : c.count + switchCount xs ≤ T) (cheap : J.vs.length * detachCost G C T ≤ e) :
    Leads G.p G.lib ⟨0x7a67c7#64, q, o, m, fs⟩ fun out => out.pc = 0x7a67c7#64 ∧ out.fsBase = fs ∧
      DetachHead J J.vs.length out.regs ∧ ∃ cs c', MoreLoaded c c' ∧
        c'.count ≤ c.count + switchCount xs ∧ c'.view = some (p, F) ∧
        HoldRun G V C S H (verifyFrame H.sp J) n { s with coins := cs } t l W c' depth
          (e - J.vs.length * detachCost G C T) out.regs out.mem ∧
        VerifySlots H.sp H.b p J out.mem ∧ DetachRows J.toVerifyPlace xs F c' out.mem J.vs.length :=
  leads_detachFrom (s := s) (c := c) rt blocks lib coins undo types deep deep' site down chain
    settled J.vs.length 0 s.coins c e q o m fs rfl parts code slots run head
    (fun _ _ low => absurd low (Nat.not_lt_zero _)) .refl view fits cheap

end BtcLean.Impl.ISA.X86.Chain
