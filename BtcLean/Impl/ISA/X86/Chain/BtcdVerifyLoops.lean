import BtcLean.Impl.ISA.X86.Chain.BtcdVerifyDetach
import BtcLean.Impl.ISA.X86.Chain.BtcdVerifyDone
import BtcLean.Impl.ISA.X86.Chain.BtcdVerifyPlus
import BtcLean.Impl.ISA.X86.Chain.BtcdVerifyStop
import BtcLean.Impl.ISA.X86.Chain.BtcdVerifyTurn
import BtcLean.Impl.ISA.X86.Chain.VerifyFailed
import BtcLean.Impl.ISA.X86.Chain.VerifyPassed

/-!
  # The loops of btcd's verifyReorganizationValidity on x86-64

  Checked claims:
  * `leads_verifyLoops`: the function loads the blocks to detach and checks the blocks to
    attach. Then it returns.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (CoinState CoinView Given IndexView)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.RV64.Chain
open Wide Go

variable {G : Program} {V : IndexView} {C : CoinView} {S : Given} {H : HoldSite} {J : VerifyPlace}
  {n : List (Word × Nat)} {s : BestStore} {t g p fs : Word} {l : List BlockHeader}
  {xs ys F : List BtcLean.Block} {W : Word → Word} {c : CoinState} {depth e T N : Nat}
  {q : Nat → Word} {o : Flags} {m : Memory}

/-- This bounds the cost of the loops for `a` blocks to detach and `b` blocks to attach. -/
def verifyCost (G : Program) (V : IndexView) (C : CoinView) (T N a b : Nat) : Nat :=
  a * detachCost G C T + b * attachCost G V C T N + b * V.total N

/-- The function runs both loops and returns. -/
theorem leads_verifyLoops (rt : Runtime G) (blocks : BlockLibrary G) (lib : IndexLibrary G V)
    (coins : CoinLibrary G V C H.b) (undo : UndoLibrary G V C H.b g) (types : SwitchTypes S)
    (parts : Linked G.p VerifyPart.image m)
    (code : Linked G.p C.code m) (locks : Linked G.p BtcdLockAMD64.image m)
    (states : Linked G.p BtcdIndexAMD64.image m) (deep : G.deep + 512 ≤ depth)
    (deep' : C.deep ≤ depth) (site : VerifySite G S H g J) (slots : VerifySlots H.sp H.b p J m)
    (run : HoldRun G V C S H (verifyFrame H.sp J) n s t l W c depth e q m)
    (down : Downward G.base C S c.stored J.vs xs F) (up : Upward G.base C S c.stored J.ws ys F)
    (chain : c.chain = xs ++ F) (branch : J.ws ≠ []) (head : DetachHead J 0 q)
    (start : ∀ B ∈ ys, B.header.hash ≠ C.params.genesis.header.hash) (settled : c.ahead = none)
    (view : c.view = some (p, xs ++ F)) (known : ∀ v ∈ J.ws, (v + 112#64, 1) ∈ s.status)
    (valid : ∀ (j : Nat) (v : Word) (B : BtcLean.Block), J.ws[j]? = some v → ys[j]? = some B →
      W v &&& 2#64 ≠ 0#64 → C.accepts (C.after ((ys.take j).reverse ++ F)) B ∧
        C.exist (C.after ((ys.take j).reverse ++ F)) B)
    (size : s.dirty.card + J.ws.length ≤ N) (low : Canonical J.back)
    (fits : c.count + switchCount xs + switchCount ys ≤ T)
    (cheap : verifyCost G V C T N J.vs.length J.ws.length ≤ e) :
    Leads G.p G.lib ⟨0x7a67c7#64, q, o, m, fs⟩ fun out => out.pc = J.back ∧ out.fsBase = fs ∧
      VerifyExit G H.sp J out.regs ∧ ∃ s' c' q',
        (VerifyResult J out.regs out.mem ∧ VerifyPassed G V C S H J (verifyFrame H.sp J) n s t l W c
          xs ys F
          depth s' c' (e - verifyCost G V C T N J.vs.length J.ws.length) q' out.mem) ∨
        readLE out.mem (H.sp + 416#64) 8 = ruleErrorTable ∧ ∃ k v B, VerifyFailed G V C S H J
          (verifyFrame H.sp J) n s t l
          W c xs ys F depth k v B s' c' (e - verifyCost G V C T N J.vs.length J.ws.length) q'
            out.mem := by
  unfold verifyCost at cheap ⊢
  refine ((leads_detachLoop (T := T) rt blocks lib coins undo types parts code deep deep' site
    slots run down chain head settled view (by omega) (by omega)).frozen G.keep).bind ?_
  clear run slots head
  rintro ⟨at₁, q₁, g₁, heap₁, fs₁⟩ ⟨⟨here₁, tls₁, head, cs₁, c₁, more₁, count₁, view₁, run, slots,
    rows⟩, frozen⟩
  dsimp only at here₁ tls₁ head run slots rows frozen
  x_transport frozen
  subst here₁ tls₁
  refine ((leads_verifyTurn lib coins parts site slots run branch head).frozen G.keep).bind ?_
  clear run slots head
  rintro ⟨at₂, q₂, g₂, heap₂, fs₂⟩ ⟨⟨here₂, tls₂, head, run, slots, loop, one₂, two₂⟩, frozen⟩
  dsimp only at here₂ tls₂ head run slots loop one₂ two₂ frozen
  x_transport frozen
  subst here₂ tls₂
  have old := rows.same le_rfl one₂ two₂ (fun _ _ _ one => one) (fun _ _ one => one)
  refine ((leads_attachLoop (s := { s with coins := cs₁ }) (T := T) (N := N) rt lib coins undo
    types parts code locks states deep deep' site (more₁.stored ▸ up) start
    (more₁.ahead.trans settled) known valid size (by omega) view₁ slots loop old run head
      (by omega)).frozen G.keep).bind ?_
  clear run slots head loop old rows
  rintro ⟨at₃, q₃, g₃, heap₃, fs₃⟩ ⟨⟨here₃, tls₃, head, pass, s₃, c₃, turn⟩ |
    ⟨here₃, tls₃, j, v, B, here, at_, pass, fail, x, w, s₃, c₃, e₃, le₃, stop⟩, frozen⟩
  · dsimp only at here₃ tls₃ head turn frozen
    x_transport frozen
    subst here₃ tls₃
    obtain ⟨run, more, moved, few, count, view₃, slots, loop, old, new⟩ := turn
    have moved : StoreMoved s s₃ := ⟨moved.array, moved.room, moved.status⟩
    refine (leads_verifyDone lib coins parts site slots run head low).mono ?_
    rintro ⟨at₄, q₄, g₄, heap₄, fs₄⟩ ⟨here₄, tls₄, exit, result, run, one₄, two₄, three₄⟩
    dsimp only at here₄ tls₄ exit result run one₄ two₄ three₄
    rw [List.take_length] at run
    refine ⟨here₄, tls₄, exit, s₃, c₃, q₃, .inl ⟨result, run.less (.refl _)
      (fun r mem => ⟨r, mem, .refl⟩) (by omega), more₁.trans more, moved, few, ?_, pass,
      old.same le_rfl one₄ two₄ (fun _ _ _ one => one) (fun _ _ one => one),
      new.same le_rfl three₄ fun _ _ _ one => one⟩⟩
    have := switchCount_le (xs := ys) (k := J.ws.length)
    omega
  · dsimp only at here₃ tls₃ stop frozen
    x_transport frozen
    subst here₃ tls₃
    obtain ⟨run, more, moved, few, count, view₃, slots, cells, error⟩ := stop
    have moved : StoreMoved s s₃ := ⟨moved.array, moved.room, moved.status⟩
    have lt := (List.getElem?_eq_some_iff.mp here).1
    dsimp only at few
    have part : (J.ws.length - j) * V.total (s.dirty.card + J.ws.length) ≤
        J.ws.length * V.total N := Nat.mul_le_mul (Nat.sub_le _ _) (lib.mono size)
    have part' : (j + 1) * attachCost G V C T N ≤ J.ws.length * attachCost G V C T N :=
      Nat.mul_le_mul_right _ lt
    refine (leads_failLoop (N := s.dirty.card + J.ws.length) lib coins parts locks states deep site
      (moved.status ▸ known) (fun v mem => ?_) up.nodup low slots cells error run here (by omega)
      (by omega)).mono ?_
    · obtain ⟨i, low, rfl⟩ := List.mem_iff_getElem.mp mem
      exact ⟨_, _, (up.2 i _ _ (List.getElem?_eq_getElem low)
        (List.getElem?_eq_getElem (up.1 ▸ low))).node⟩
    rintro ⟨at₄, q₄, g₄, heap₄, fs₄⟩ ⟨here₄, tls₄, exit, table, -, s₄, q', moved₄, few₄, run⟩
    dsimp only at here₄ tls₄ exit table run
    refine ⟨here₄, tls₄, exit, s₄, c₃, q', .inr ⟨table, j, v, B, run.less (.refl _)
      (fun r mem => ⟨r, mem, .refl⟩) (by omega), more₁.trans more, moved.trans moved₄, few₄, ?_,
      view₃, here, at_, pass, fail⟩⟩
    have := switchCount_le (xs := ys) (k := j + 1)
    omega

end BtcLean.Impl.ISA.X86.Chain
