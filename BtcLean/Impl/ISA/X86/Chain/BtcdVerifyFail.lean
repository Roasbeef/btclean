import BtcLean.Impl.ISA.X86.Chain.AttachStop
import BtcLean.Impl.ISA.X86.Chain.FailSlots
import BtcLean.Impl.ISA.X86.Chain.HoldMark
import BtcLean.Impl.ISA.X86.Chain.HoldTactic
import BtcLean.Impl.ISA.X86.Chain.VerifyExit
import BtcLean.Impl.ISA.X86.Chain.VerifyParts
import BtcLean.Impl.ISA.X86.Chain.VerifySite

/-!
  # btcd's verifyReorganizationValidity returns an error on x86-64

  If the check of a block fails, then the function marks the node. It also marks the nodes
  behind it.

  Checked claims:
  * `leads_failFirst`: the function marks the node of the block.
  * `leads_failStep`: it marks one of the nodes behind it.
  * `leads_failLast`: it returns the error.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (ChainAt CoinState CoinView Given IndexView cursor mem_elements)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.RV64.Chain
open Wide Go

variable {G : Program} {V : IndexView} {C : CoinView} {S : Given} {H : HoldSite} {J : VerifyPlace}
  {n : List (Word × Nat)} {s : BestStore} {t v x w y p g fs : Word} {l : List BlockHeader}
  {W : Word → Word} {c : CoinState} {depth e k : Nat} {q : Nat → Word} {o : Flags} {m : Memory}
  {h : BlockHeader} {a : List BlockHeader}

set_option maxRecDepth 65536 in
/-- The function marks the node of the block. -/
theorem leads_failFirst (lib : IndexLibrary G V) (coins : CoinLibrary G V C H.b)
    (parts : Linked G.p VerifyPart.image m) (locks : Linked G.p BtcdLockAMD64.image m)
    (states : Linked G.p BtcdIndexAMD64.image m) (deep : G.deep + 512 ≤ depth)
    (site : VerifySite G S H g J) (slots : VerifySlots H.sp H.b p J m)
    (cells : AttachCells H.sp (cursor J.ls k) v x w m) (error : q 0 = ruleErrorTable)
    (run : HoldRun G V C S H ((x, 8) :: verifyFrame H.sp J) n s t l W c depth e q m)
    (here : J.ws[k]? = some v) (known : (v + 112#64, 1) ∈ s.status)
    (chain : ChainAt G.base S v (h :: a)) (cheap : V.total s.dirty.card ≤ e) :
    Leads G.p G.lib ⟨0x7a7085#64, q, o, m, fs⟩ fun out => out.pc = 0x7a71eb#64 ∧ out.fsBase = fs ∧
      out.regs 2 = cursor J.ls (k + 1) ∧ FailSlots H.sp H.b J.back J.base (q 3) out.mem ∧ ∃ hs,
        HoldRun G V C S H (verifyFrame H.sp J) n { s with marks := hs, dirty := insert v s.dirty } t
          l (withFlag W v 4#64) c depth (e - V.total s.dirty.card) out.regs out.mem := by
  obtain ⟨back, chain', down, up, view, room, three⟩ := slots
  obtain ⟨element, node, cell, pointer⟩ := cells
  obtain ⟨store, cache, cache', index, high, frame, spill, own₁, own₂, own₃, few, few', lists,
    kept⟩ := id site
  obtain ⟨shown₃, input₃, place₃, -, -, -⟩ := id run.site
  xhold_facts
  xgo_run
  xhold_call (run.enter lib coins ?_ ?_ ?_).mark (b := 4#64) lib coins locks states ?_ ?_ deep ?_
    ?_ ?_ known chain cheap with [hs, W', q₁, g₁, heap] rfl
  obtain ⟨y, mem, at_, some, ⟨list, -⟩, next⟩ :=
    (lists.same fun r mem => run.quiet r (kept r mem)).two.step here
  rw [at_] at element
  have shown := lists.shown _ (.tail _ (.tail _ (List.mem_append_right _ (mem_elements mem))))
  have away := run.clear _ (kept _ (.tail _ (.tail _ (List.mem_append_right _ (mem_elements mem)))))
  xgo_run
  rw [ite_eq_right lists.some.2]
  rcases next with ⟨link, stop⟩ | ⟨link, other⟩
  · xgo_run
    refine .done ⟨rfl, rfl, stop.symm, ⟨?_, ?_, ?_, ?_, ?_⟩, hs, (run.stores lib coins ?_ ?_).less
      (List.sublist_cons_self _ _) (fun r mem => ⟨r, mem, .refl⟩) le_rfl⟩
    all_goals xhold_side
  · xgo_run
    rw [ite_eq_right other.symm]
    refine .done ⟨rfl, rfl, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩, hs, (run.stores lib coins ?_ ?_).less
      (List.sublist_cons_self _ _) (fun r mem => ⟨r, mem, .refl⟩) le_rfl⟩
    all_goals xhold_side

set_option maxRecDepth 65536 in
/-- The function marks one of the nodes behind it. -/
theorem leads_failStep (lib : IndexLibrary G V) (coins : CoinLibrary G V C H.b)
    (parts : Linked G.p VerifyPart.image m) (locks : Linked G.p BtcdLockAMD64.image m)
    (states : Linked G.p BtcdIndexAMD64.image m) (deep : G.deep + 512 ≤ depth)
    (site : VerifySite G S H g J) (slots : FailSlots H.sp H.b J.back J.base x m)
    (run : HoldRun G V C S H (verifyFrame H.sp J) n s t l W c depth e q m)
    (head : q 2 = cursor J.ls k) (here : J.ws[k]? = some v) (known : (v + 112#64, 1) ∈ s.status)
    (chain : ChainAt G.base S v (h :: a)) (cheap : V.total s.dirty.card ≤ e) :
    Leads G.p G.lib ⟨0x7a71eb#64, q, o, m, fs⟩ fun out => out.pc = 0x7a71eb#64 ∧ out.fsBase = fs ∧
      out.regs 2 = cursor J.ls (k + 1) ∧ FailSlots H.sp H.b J.back J.base x out.mem ∧ ∃ hs,
        HoldRun G V C S H (verifyFrame H.sp J) n { s with marks := hs, dirty := insert v s.dirty } t
          l (withFlag W v 8#64) c depth (e - V.total s.dirty.card) out.regs out.mem := by
  obtain ⟨back, base, chain', table, error⟩ := slots
  obtain ⟨store, cache, cache', index, high, frame, spill, own₁, own₂, own₃, few, few', lists,
    kept⟩ := id site
  obtain ⟨shown₃, input₃, place₃, -, -, -⟩ := id run.site
  obtain ⟨y, mem, at_, some, ⟨list, type, value⟩, next⟩ :=
    (lists.same fun r mem => run.quiet r (kept r mem)).two.step here
  rw [at_] at head
  have shown := lists.shown _ (.tail _ (.tail _ (List.mem_append_right _ (mem_elements mem))))
  have away := run.clear _ (kept _ (.tail _ (.tail _ (List.mem_append_right _ (mem_elements mem)))))
  xhold_facts
  xgo_run
  rw [ite_eq_right some]
  xgo_run
  xhold_call (run.enter lib coins ?_ ?_ ?_).mark (b := 8#64) lib coins locks states ?_ ?_ deep ?_
    ?_ ?_ known chain cheap with [hs, W', q₁, g₁, heap] rfl
  clear next list type value
  obtain ⟨y', mem', at', some', ⟨list, -⟩, next⟩ :=
    (lists.same fun r mem => run.quiet r (kept r mem)).two.step here
  obtain rfl := at_.symm.trans at'
  xgo_run
  rw [ite_eq_right lists.some.2]
  rcases next with ⟨link, stop⟩ | ⟨link, other⟩
  · xgo_run 0
    refine .done ⟨rfl, rfl, stop.symm, ⟨?_, ?_, ?_, ?_, ?_⟩, hs, run.stores lib coins ?_ ?_⟩
    all_goals xhold_side
  · xgo_run
    rw [ite_eq_right other.symm]
    refine .done ⟨rfl, rfl, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩, hs, run.stores lib coins ?_ ?_⟩
    all_goals xhold_side

/-- The function returns the error. -/
theorem leads_failLast (lib : IndexLibrary G V) (coins : CoinLibrary G V C H.b)
    (parts : Linked G.p VerifyPart.image m) (site : VerifySite G S H g J)
    (slots : FailSlots H.sp H.b J.back J.base x m)
    (run : HoldRun G V C S H (verifyFrame H.sp J) n s t l W c depth e q m) (head : q 2 = 0#64)
    (low : Canonical J.back) :
    Leads G.p G.lib ⟨0x7a71eb#64, q, o, m, fs⟩ fun out => out.pc = J.back ∧ out.fsBase = fs ∧
      VerifyExit G H.sp J out.regs ∧ readLE out.mem (H.sp + 416#64) 8 = ruleErrorTable ∧
        readLE out.mem (H.sp + 424#64) 8 = x ∧
        HoldRun G V C S H (verifyFrame H.sp J) n s t l W c depth e q out.mem := by
  obtain ⟨back, base, chain', table, error⟩ := slots
  obtain ⟨store, cache, cache', index, high, frame, spill, own₁, own₂, own₃, few, few', lists,
    kept⟩ := id site
  xhold_facts
  xgo_run
  xgo_run
  refine .done ⟨rfl, rfl, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, run.stores lib coins ?_ run.regs⟩
  all_goals xhold_side

end BtcLean.Impl.ISA.X86.Chain
