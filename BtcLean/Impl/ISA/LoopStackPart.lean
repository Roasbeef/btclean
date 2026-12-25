import BtcLean.Impl.ISA.LoopRebuild
import BtcLean.Impl.ISA.LoopStackAfter

/-!
  # An opcode on the main stack keeps the rest of btcd's loop state

  Checked claims:
  * If an opcode does what the rule says for the main stack and changes nothing
    else, then the memory holds the new state of the rule.
-/

namespace BtcLean.Impl.ISA.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (ExecState ScriptError SigVersion)

variable {j : Job} {v : Visit} {m heap : Memory} {err : Word}
  {out : Except ScriptError (List (List UInt8))}

/-- The two cells of the main stack. -/
private theorem listed (pl : Place) (conds : Word) (room : Nat) (version : SigVersion) :
    ∀ r ∈ [(pl.vm + 296, 8), (pl.main, 24 * 1003)],
      ∃ k ∈ [1, 5], (cells pl conds room version)[k]? = some r := by
  intro r mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact ⟨1, by simp, rfl⟩
  · exact ⟨5, by simp, rfl⟩

/-- The contract for an opcode on the main stack gives the contract for any
opcode. -/
theorem StackAfter.after (g : Given j v m) (h : StackAfter j v m out err heap) :
    After j v m (out.map fun s => { v.st with stack := s }) err heap := by
  obtain ⟨spent, result⟩ := h
  have wide : GoSpent j.H v.a.sp (slots v.a.sp :: cells j.pl v.conds v.room j.ctx.sigVersion)
      j.fee m heap := by
    refine spent.wider (fun r mem => ?_) le_rfl
    rcases List.mem_cons.mp mem with rfl | mem
    · exact .head _
    · obtain ⟨k, _, eq⟩ := listed j.pl v.conds v.room j.ctx.sigVersion r mem
      exact .tail _ (List.mem_of_getElem? eq)
  refine ⟨wide, ?_⟩
  cases out with
  | error e => exact result
  | ok s =>
    obtain ⟨nil, J, items, fresh, rfl, stack⟩ := result
    refine ⟨nil, J, v.conds, v.room, fresh, .inl ⟨rfl, rfl⟩, ?_⟩
    have top : 48 ≤ v.a.top := g.area.2.ge
    exact g.holds.rebuild [1, 5]
      (g.holds.calm g.frame top wide fun x new => (fresh x new).2)
      (fun i q at_ ne => (g.holds.others g.frame top spent [1, 5] (listed _ _ _ _) at_ ne).1)
      (fun r mem => owned_joined (g.holds.owned r mem) spent.grown fun x new => (fresh x new).2)
      (.inr ⟨items, rfl, stack⟩) (.inl ⟨by decide, by decide, rfl⟩)
      (.inl ⟨by decide, by decide, rfl⟩) (.inl ⟨by decide, rfl⟩) (.inl ⟨by decide, rfl⟩)
      (.inl ⟨by decide, by decide, rfl, rfl⟩)

end BtcLean.Impl.ISA.Loop
