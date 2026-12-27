import BtcLean.Impl.ISA.X86.Chain.BtcdVerifyWhole
import BtcLean.Impl.ISA.X86.Chain.HoldFrame
import BtcLean.Impl.ISA.X86.Chain.HoldMemory
import BtcLean.Impl.ISA.X86.Chain.HoldTactic
import BtcLean.Impl.ISA.X86.Chain.SwitchParts
import BtcLean.Impl.ISA.X86.Chain.SwitchSite
import BtcLean.Impl.ISA.X86.Chain.SwitchSlots

/-!
  # btcd's reorganizeChain checks the other branch first, on x86-64

  Checked claims:
  * `leads_switchCall`: the function calls verifyReorganizationValidity. It goes on with the
    loaded blocks, or it returns the RuleError.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (CoinState CoinView Given IndexView frame_nat listRanges same_off)
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.RV64.Chain
open Wide Go

variable {G : Program} {V : IndexView} {C : CoinView} {S : Given} {H : HoldSite}
  {b f n : List (Word × Nat)} {s : BestStore} {t g sp D L back base fs : Word}
  {l : List BlockHeader} {ds ls vs ws : List Word} {xs ys F : List BtcLean.Block}
  {P : BtcLean.Block} {W : Word → Word}
  {c : CoinState} {depth d e T N : Nat} {q : Nat → Word} {o : Flags} {m : Memory}

/-- The frame and the return address with the arguments. -/
abbrev switchOpen (sp : Word) : List (Word × Nat) := [(sp, 256), (sp + 256#64, 32)]

/-- This bounds the cost of verifyReorganizationValidity for `a` blocks to detach and `b` blocks
to attach. -/
def checkCost (G : Program) (V : IndexView) (C : CoinView) (T N a b : Nat) : Nat :=
  openCost G a b + verifyCost G V C T N a b

set_option maxRecDepth 65536 in
/-- The function calls verifyReorganizationValidity. -/
theorem leads_switchCall (rt : Runtime G) (blocks : BlockLibrary G) (lib : IndexLibrary G V)
    (coins : CoinLibrary G V C H.b) (undo : UndoLibrary G V C H.b g) (types : SwitchTypes S)
    (views : Linked G.p BtcdViewAMD64.image m)
    (starts : Linked G.p SwitchPart.image m) (parts : Linked G.p VerifyPart.image m)
    (code : Linked G.p C.code m) (locks : Linked G.p BtcdLockAMD64.image m)
    (states : Linked G.p BtcdIndexAMD64.image m)
    (run : HoldCall G V C S H f n s t l W c depth e q m) (at_ : H.sp = sp + 256#64)
    (split : d + 664 ≤ depth) (deep : G.deep + 512 ≤ d) (deep' : C.deep ≤ d)
    (use : Covered [(sp + 256#64, 32)] f) (leave : Covered b f)
    (far : ∀ r ∈ b, Away r [(sp + 256#64, 32)])
    (spill : Owned (reads G.p) (writes G.p) 8 (sp + 256#64, 32))
    (link : readLE m (sp + 256#64) 8 = back) (saved : q 5 = base) (a₀ : q 0 = H.b) (a₁ : q 3 = D)
    (a₂ : q 1 = L)
    (lists : SwitchLists G m D L ds ls vs ws)
    (kept : ∀ r ∈ listRanges D L ds ls, r ∈ b ++ H.kept)
    (plan : SwitchPlan G.base C S W s.status c t l vs ws xs ys F P)
    (store : StoreSite G S H.b g) (cache : Shown (reads G.p) 8 (H.b + 184#64, 8))
    (cache' : Within S.I (H.b + 184#64, 8)) (index : Shown (reads G.p) 8 (H.b + 160#64, 16))
    (size : s.dirty.card + ws.length ≤ N) (fits : c.count + switchCount xs + switchCount ys ≤ T)
    (cheap : checkCost G V C T N vs.length ws.length ≤ e) :
    Leads G.p G.lib ⟨0x7a5d00#64, q, o, m, fs⟩ fun out => ∃ J s' c' e',
      J = ⟨⟨D, L, ds, ls, vs, ws, J.one, J.two, J.three, 0x7a5d37#64⟩, sp + 248#64⟩ ∧
      e ≤ e' + checkCost G V C T N vs.length ws.length ∧
      ((out.pc = 0x7a5d37#64 ∧ out.fsBase = fs ∧ out.regs 5 = sp + 248#64 ∧
          SwitchSite G S (H.inner sp b m) g J.toVerifyPlace ∧ VerifyResult J out.regs out.mem ∧
          VerifyPassed G V C S (H.inner sp b m) J (switchFrame sp J.toVerifyPlace)
            (verifyArrays J ++ n) s t l W c xs ys F (d + 408) s' c' e' out.regs out.mem ∧
          readLE out.mem (sp + 256#64) 8 = back ∧ readLE out.mem (sp + 248#64) 8 = base ∧
          readLE out.mem (sp + 264#64) 8 = H.b ∧ readLE out.mem (sp + 272#64) 8 = D ∧
          readLE out.mem (sp + 280#64) 8 = L) ∨
        out.pc = back ∧ out.fsBase = fs ∧ out.regs 0 = ruleErrorTable ∧ out.regs 5 = base ∧
          HoldRegs G (H.sp + 8#64) out.regs ∧
          ∃ k v B q', VerifyFailed G V C S (H.inner sp b m) J (switchOpen sp) n s t l W c xs ys F
            (d + 408) k v B s' c' e' q' out.mem) := by
  unfold checkCost at cheap ⊢
  have was := run
  have low : Canonical back := by
    rw [← link, ← at_]
    exact run.link
  have sub : sp = H.sp - BitVec.ofNat 64 256 := by rw [at_]; bv_omega
  have top' : q 4 = sp + 256#64 := run.regs.top.trans at_
  have bound : (readLE S.start (G.thread + 16#64) 8).toNat < _ := run.now.stack.bound_below
    (n := 120) (e := 18446744073709551496) rfl
    (by omega)
  rw [at_] at bound
  have guard : Shown (reads G.p) 8 (G.thread + 16#64, 8) := run.now.world.guard
  have guard_in : Within S.I (G.thread + 16#64, 8) := run.now.world.guard_in
  obtain ⟨-, thread, low_zero, high_zero, forward⟩ := id run.regs
  have frame : Owned (reads G.p) (writes G.p) _ _ :=
    run.now.stack.owned (n := 256) (by omega) (by decide)
  rw [← sub] at frame
  have high : sp.toNat + 256 ≤ G.top := by
    have below : G.heap.floor + depth ≤ H.sp.toNat := run.now.stack.low
    have top : H.sp.toNat ≤ G.top := run.now.stack.high
    rw [sub, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  have run := run.enter (d := d + 408) (a := [(sp + 256#64, 32)]) (q' := X86.put q 4 (sp + 8#64))
    sub (by omega) (by decide) (by decide) use (List.pairwise_singleton _ _) leave far
      (by hold_regs)
  simp only [BitVec.add_assoc, addLiterals] at bound
  have still := run.now.world.still
  have skirts := run.now.skirts
  have apart := run.apart
  xgo_run
  rw [ite_eq_right (Nat.not_le.mpr bound)]
  xgo_run
  have callee : sp + 18446744073709551208#64 + 408#64 = sp := by
    rw [BitVec.add_assoc]
    simp only [addLiterals, BitVec.add_zero]
  refine ((leads_verify (H := H.inner sp b m) (sp := sp + 18446744073709551208#64)
    (b := [(sp + 48#64, 208), (sp + 256#64, 32)]) (back := 0x7a5d37#64) (base := sp + 248#64)
    (T := T) (N := N) rt blocks lib coins undo types
      views parts code locks states (run.enter lib coins ?_ ?_ ?_) ?_ (Nat.le_refl _) deep deep'
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (lists.same ?_) (fun r mem => List.mem_append_right _
        (kept r mem)) plan store cache cache' index size fits cheap).frozen G.keep).bind ?_
  · xhold_stores
  · hold_regs
  · simp only [readMemory, Canonical]
    decide
  · exact callee.symm
  · rw [callee]
    exact List.forall_mem_singleton.mpr ⟨(sp, 256), .head _, by region⟩
  · exact List.forall_mem_cons.mpr ⟨⟨(sp, 256), .head _, by region⟩,
      List.forall_mem_singleton.mpr ⟨(sp + 256#64, 32), .tail _ (.head _), .refl⟩⟩
  · rw [callee]
    exact List.forall_mem_cons.mpr ⟨List.forall_mem_singleton.mpr (by region),
      List.forall_mem_singleton.mpr (List.forall_mem_singleton.mpr (by region))⟩
  · rw [callee]
    intro r mem x hit
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · unfold Hits at hit
      dsimp only at hit
      by_cases one : (x - sp).toNat < 48
      · exact ⟨(sp, 48), .head _, one⟩
      · exact ⟨(sp + 48#64, 208), .tail _ (.head _), by unfold Hits; dsimp only; bv_omega⟩
    · exact ⟨_, .tail _ (.tail _ (.head _)), hit⟩
  · rw [callee]
    region
  · rw [callee]
    simp only [readMemory]
  · simp only [↓readPut, readKnown]
  · simp only [↓readPut, readKnown, a₀]
  · simp only [↓readPut, readKnown, a₁]
  · simp only [↓readPut, readKnown, a₂]
  · exact fun r mem => same_off (w := [(sp, 256), (sp + 256#64, 32)]) (by xhold_stores)
      fun u at_ => run.clear r (kept r mem) u (.tail _ (.tail _ (.tail _ at_)))
  rintro ⟨at₁, q₁, g₁, heap₁, fs₁⟩ ⟨⟨here₁, tls₁, base₁, same, J, s', c', e', eq, le, out⟩, frozen⟩
  dsimp only at here₁ tls₁ base₁ same out frozen
  have same₁ := same _ (.head _)
  have same₂ := same _ (.tail _ (.head _))
  have b₀ : readLE heap₁ (sp + 248#64) 8 = base :=
    (same₁.read (by region)).trans (by simp only [readMemory])
  have b₁ : readLE heap₁ (sp + 256#64) 8 = back :=
    (same₂.read (by region)).trans (by simp only [readMemory, link])
  have b₂ : readLE heap₁ (sp + 264#64) 8 = H.b :=
    (same₂.read (by region)).trans (by simp only [readMemory])
  have b₃ : readLE heap₁ (sp + 272#64) 8 = D :=
    (same₂.read (by region)).trans (by simp only [readMemory])
  have b₄ : readLE heap₁ (sp + 280#64) 8 = L :=
    (same₂.read (by region)).trans (by simp only [readMemory])
  clear run same same₁ same₂
  x_transport frozen
  subst here₁ tls₁
  rcases out with ⟨result, passed, own⟩ | ⟨table, k, v, B, failed⟩
  · refine .done ⟨J, s', c', e', eq, le, .inl ⟨rfl, rfl, base₁, ?_, result, passed, b₁, b₀, b₂, b₃,
      b₄⟩⟩
    rw [eq] at own ⊢
    exact ⟨store, cache, cache', high, frame, spill, own _ (.head _), own _ (.tail _ (.head _)),
      own _ (.tail _ (.tail _ (.head _))), plan.few, plan.few', lists, kept⟩
  · have top := failed.run.regs.top
    have slot : sp + 18446744073709551208#64 + 416#64 = sp + 8#64 := by
      rw [BitVec.add_assoc]
      simp only [addLiterals]
    rw [slot] at table
    have at_q : q₁ 4 = sp + 8#64 := by rw [top, ← callee]
    xgo_run
    xgo_run
    refine .done ⟨J, s', c', e', eq, le, .inr ⟨rfl, rfl, ?_, ?_, ?_, k, v, B, q₁, failed⟩⟩
    · simp only [↓readPut, readKnown]
    · simp only [↓readPut, readKnown]
    · have r := failed.run.regs
      rw [at_, BitVec.add_assoc]
      simp only [addLiterals]
      refine ⟨by simp only [↓readPut, readKnown], ?_, ?_, ?_, ?_⟩ <;>
        simp only [↓readPut, readKnown, Forward]
      exacts [r.thread, r.low, r.high, r.forward]

end BtcLean.Impl.ISA.X86.Chain
