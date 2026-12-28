import BtcLean.Impl.ISA.BlockImages.BtcdJumpsRV64
import BtcLean.Impl.ISA.RV64.Chain.AttachStop
import BtcLean.Impl.ISA.RV64.Chain.FailSlots
import BtcLean.Impl.ISA.RV64.Chain.HoldMark
import BtcLean.Impl.ISA.RV64.Chain.HoldTactic
import BtcLean.Impl.ISA.RV64.Chain.VerifyParts
import BtcLean.Impl.ISA.RV64.Chain.VerifySite

/-!
  # btcd's verifyReorganizationValidity returns an error

  If the check of a block fails, then the function marks the node. It also marks the nodes
  behind it.

  Checked claims:
  * `leads_failFirst`: the function marks the node of the block.
  * `leads_failStep`: it marks one of the nodes behind it.
  * `leads_failLast`: it returns the error.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

variable {G : Program} {V : IndexView} {C : CoinView} {S : Given} {H : HoldSite} {J : VerifyPlace}
  {n : List (Word × Nat)} {s : BestStore} {t v x w y p g : Word} {l : List BlockHeader}
  {W : Word → Word} {c : CoinState} {depth e k : Nat} {q : Nat → Word} {m : Memory}
  {h : BlockHeader} {a : List BlockHeader}

set_option maxRecDepth 65536 in
/-- The function marks the node of the block. -/
theorem leads_failFirst (lib : IndexLibrary G V) (coins : CoinLibrary G V C H.b)
    (parts : Linked G.p VerifyPart.image m) (locks : Linked G.p BtcdLockRV64.image m)
    (states : Linked G.p BtcdIndexRV64.image m) (deep : G.deep + 512 ≤ depth)
    (site : VerifySite G S H g J) (slots : VerifySlots H.sp H.b p J m)
    (cells : AttachCells H.sp (cursor J.ls k) v x w m) (error : q 10 = ruleErrorTable)
    (run : HoldRun G V C S H ((x, 8) :: verifyFrame H.sp J) n s t l W c depth e q m)
    (here : J.ws[k]? = some v) (known : (v + 112#64, 1) ∈ s.status)
    (chain : ChainAt G S v (h :: a)) (cheap : V.total s.dirty.card ≤ e) :
    Leads G.p G.lib ⟨0x2e0a24#64, q, m⟩ fun o => o.pc = 0x2e0afa#64 ∧
      o.regs 5 = cursor J.ls (k + 1) ∧ FailSlots H.sp H.b J.back (q 11) o.mem ∧ ∃ hs,
        HoldRun G V C S H (verifyFrame H.sp J) n { s with marks := hs, dirty := insert v s.dirty } t
          l (withFlag W v 4#64) c depth (e - V.total s.dirty.card) o.regs o.mem := by
  obtain ⟨back, chain', down, up, view, room, three⟩ := slots
  obtain ⟨element, node, cell, pointer⟩ := cells
  obtain ⟨store, cache, cache', index, high, frame, spill, own₁, own₂, own₃, few, few', lists,
    kept⟩ := id site
  obtain ⟨shown₃, input₃, place₃, -, -, -⟩ := id run.site
  hold_facts
  go_run
  hold_call (run.scratch lib coins ?_ ?_ ?_).mark (b := 4#64) lib coins locks states ?_ ?_ deep ?_
    ?_ ?_ known chain ?_ cheap with [hs, W', q₁, heap] rfl
  obtain ⟨y, mem, at_, some, ⟨list, -⟩, next⟩ :=
    (lists.same fun r mem => run.quiet r (kept r mem)).two.step here
  rw [at_] at element
  have shown := lists.shown _ (.tail _ (.tail _ (List.mem_append_right _ (mem_elements mem))))
  have away := run.clear _ (kept _ (.tail _ (.tail _ (List.mem_append_right _ (mem_elements mem)))))
  go_run
  rw [ite_eq_right lists.some.2]
  rcases next with ⟨link, stop⟩ | ⟨link, other⟩
  · go_run
    refine .done ⟨rfl, stop.symm, ⟨?_, ?_, ?_, ?_⟩, hs, (run.scratch lib coins ?_ ?_ ?_).less
      (List.sublist_cons_self _ _) (fun r mem => ⟨r, mem, .refl⟩) le_rfl⟩
    all_goals hold_side
  · go_run
    rw [ite_eq_right other.symm]
    refine .done ⟨rfl, ?_, ⟨?_, ?_, ?_, ?_⟩, hs, (run.scratch lib coins ?_ ?_ ?_).less
      (List.sublist_cons_self _ _) (fun r mem => ⟨r, mem, .refl⟩) le_rfl⟩
    all_goals hold_side

set_option maxRecDepth 65536 in
/-- The function marks one of the nodes behind it. -/
theorem leads_failStep (lib : IndexLibrary G V) (coins : CoinLibrary G V C H.b)
    (parts : Linked G.p VerifyPart.image m) (locks : Linked G.p BtcdLockRV64.image m)
    (states : Linked G.p BtcdIndexRV64.image m) (deep : G.deep + 512 ≤ depth)
    (site : VerifySite G S H g J) (slots : FailSlots H.sp H.b J.back x m)
    (run : HoldRun G V C S H (verifyFrame H.sp J) n s t l W c depth e q m)
    (head : q 5 = cursor J.ls k) (here : J.ws[k]? = some v) (known : (v + 112#64, 1) ∈ s.status)
    (chain : ChainAt G S v (h :: a)) (cheap : V.total s.dirty.card ≤ e) :
    Leads G.p G.lib ⟨0x2e0afa#64, q, m⟩ fun o => o.pc = 0x2e0afa#64 ∧
      o.regs 5 = cursor J.ls (k + 1) ∧ FailSlots H.sp H.b J.back x o.mem ∧ ∃ hs,
        HoldRun G V C S H (verifyFrame H.sp J) n { s with marks := hs, dirty := insert v s.dirty } t
          l (withFlag W v 8#64) c depth (e - V.total s.dirty.card) o.regs o.mem := by
  obtain ⟨back, chain', table, error⟩ := slots
  obtain ⟨store, cache, cache', index, high, frame, spill, own₁, own₂, own₃, few, few', lists,
    kept⟩ := id site
  obtain ⟨shown₃, input₃, place₃, -, -, -⟩ := id run.site
  obtain ⟨y, mem, at_, some, ⟨list, type, value⟩, next⟩ :=
    (lists.same fun r mem => run.quiet r (kept r mem)).two.step here
  rw [at_] at head
  have shown := lists.shown _ (.tail _ (.tail _ (List.mem_append_right _ (mem_elements mem))))
  have away := run.clear _ (kept _ (.tail _ (.tail _ (List.mem_append_right _ (mem_elements mem)))))
  hold_facts
  go_run
  rw [ite_eq_right some]
  go_run
  hold_call (run.scratch lib coins ?_ ?_ ?_).mark (b := 8#64) lib coins locks states ?_ ?_ deep ?_
    ?_ ?_ known chain ?_ cheap with [hs, W', q₁, heap] rfl
  clear next list type value
  obtain ⟨y', mem', at', some', ⟨list, -⟩, next⟩ :=
    (lists.same fun r mem => run.quiet r (kept r mem)).two.step here
  obtain rfl := at_.symm.trans at'
  go_run
  rw [ite_eq_right lists.some.2]
  rcases next with ⟨link, stop⟩ | ⟨link, other⟩
  · go_run 32
    refine .done ⟨rfl, stop.symm, ⟨?_, ?_, ?_, ?_⟩, hs, run.scratch lib coins ?_ ?_ ?_⟩
    all_goals hold_side
  · go_run
    rw [ite_eq_right other.symm]
    refine .done ⟨rfl, ?_, ⟨?_, ?_, ?_, ?_⟩, hs, run.scratch lib coins ?_ ?_ ?_⟩
    all_goals hold_side

/-- The function returns the error. -/
theorem leads_failLast (parts : Linked G.p VerifyPart.image m) (site : VerifySite G S H g J)
    (slots : FailSlots H.sp H.b J.back x m)
    (run : HoldRun G V C S H (verifyFrame H.sp J) n s t l W c depth e q m) (head : q 5 = 0#64)
    (even : J.back.toNat % 2 = 0) :
    Leads G.p G.lib ⟨0x2e0afa#64, q, m⟩ fun o => o.pc = J.back ∧ o.mem = m ∧
      o.regs 2 = H.sp + 408#64 ∧ o.regs 27 = G.thread ∧ o.regs 9 = ruleErrorTable ∧
        o.regs 18 = x := by
  obtain ⟨back, chain', table, error⟩ := slots
  obtain ⟨store, cache, cache', index, high, frame, spill, own₁, own₂, own₃, few, few', lists,
    kept⟩ := id site
  have thread := run.thread
  hold_facts
  go_run
  rw [even_target _ even]
  refine .done ⟨rfl, rfl, ?_, ?_, ?_, ?_⟩
  all_goals hold_side

end BtcLean.Impl.ISA.RV64.Chain
