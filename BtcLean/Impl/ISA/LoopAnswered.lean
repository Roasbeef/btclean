import BtcLean.Impl.ISA.HandlerPush
import BtcLean.Impl.ISA.LoopRebuild
import BtcLean.Impl.ISA.LoopSpared

/-!
  # An opcode that counts operations and pushes a Boolean

  btcd's opcodeCheckMultiSig pops its operands, adds the number of keys to the
  number of counted opcodes and pushes a Boolean. opcodeCheckSig does the same
  without the count. The layout is the same on both architectures.

  Checked claims:
  * If the main stack and the count have the values of the rule and nothing else
    has changed, then the memory holds the new state of the rule.
  * The pushed slice is the Boolean of the rule.
-/

namespace BtcLean.Impl.ISA.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (ExecState SigVersion)
open BtcLean.Script.Interpreter (encodeBool)

variable {j : Job} {v : Visit} {m heap : Memory} {err : Word} {ops cost : Nat} {bit : Bool}
  {ptr : Word} {rest : List Item} {start : Memory} {b : StackArea}

/-- The cells that such an opcode changes. -/
private theorem listed (pl : Place) (conds : Word) (room : Nat) (version : SigVersion) :
    ∀ r ∈ [(pl.vm + 296, 8), (pl.vm + 376, 8), (pl.main, 24 * pl.rows)],
      ∃ k ∈ [1, 4, 5], (cells pl conds room version)[k]? = some r := by
  intro r mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact ⟨1, by simp, rfl⟩
  · exact ⟨4, by simp, rfl⟩
  · exact ⟨5, by simp, rfl⟩

/-- The change of such an opcode is within the bound of the loop. -/
theorem counted_spent
    (spent : GoSpent j.H v.a.sp (slots v.a.sp ::
      [(j.pl.vm + 296, 8), (j.pl.vm + 376, 8), (j.pl.main, 24 * j.pl.rows)]) cost m heap)
    (fee : cost ≤ j.fee) :
    GoSpent j.H v.a.sp (slots v.a.sp :: cells j.pl v.conds v.room j.ctx.sigVersion) j.fee m
      heap := by
  refine spent.wider (fun r mem => ?_) fee
  rcases List.mem_cons.mp mem with rfl | mem
  · exact .head _
  · obtain ⟨k, _, eq⟩ := listed j.pl v.conds v.room j.ctx.sigVersion r mem
    exact .tail _ (List.mem_of_getElem? eq)

/-- A new main stack and a new count give the new state of the rule. -/
theorem Given.counted (g : Given j v m)
    (spent : GoSpent j.H v.a.sp (slots v.a.sp ::
      [(j.pl.vm + 296, 8), (j.pl.vm + 376, 8), (j.pl.main, 24 * j.pl.rows)]) cost m heap)
    (fee : cost ≤ j.fee) (nil : err = 0) {J : Word → Prop} {items : List Item}
    (fresh : ∀ x, J x → j.H.live heap x ∧ ¬j.H.live m x)
    (stack : Stacked j.p (fun x => v.I x ∨ J x) heap (j.pl.vm + 296) j.pl.main j.pl.rows items)
    (count : readLE heap (j.pl.vm + 376) 8 = word ops) (few : ops ≤ 201) :
    After j v m (.ok { v.st with stack := items.map Item.bytes, opCount := ops }) err heap := by
  have wide := counted_spent spent fee
  have top : 48 ≤ v.a.top := g.area.2.ge
  refine ⟨wide, nil, J, v.conds, v.room, fresh, .inl ⟨rfl, rfl⟩, ?_⟩
  exact g.holds.rebuild [1, 4, 5]
    (g.holds.calm g.frame top wide fun x new => (fresh x new).2)
    (fun i q at_ ne => (g.holds.others g.frame top spent [1, 4, 5] (listed _ _ _ _) at_ ne).1)
    (fun r mem => owned_joined (g.holds.owned r mem) spent.grown fun x new => (fresh x new).2)
    (.inr ⟨items, rfl, stack⟩) (.inl ⟨by decide, by decide, rfl⟩)
    (.inl ⟨by decide, by decide, rfl⟩) (.inr ⟨count, few⟩) (.inl ⟨by decide, rfl⟩)
    (.inl ⟨by decide, by decide, rfl, rfl⟩)

/-- A Boolean as an item. True is one new byte, and false is the empty slice. -/
theorem bool_item {p : RV64.Permissions} {I : Word → Prop} {H : GoHeap}
    (value : if bit then Span p.readable ptr 1 ∧ heap ptr = 1 ∧ ¬H.live m ptr ∧ H.live heap ptr
      else ptr = 0) :
    ∃ (J : Word → Prop) (x : Item), (∀ y, J y → H.live heap y ∧ ¬H.live m y) ∧
      x = ⟨ptr, bit.toNat, encodeBool bit⟩ ∧ x.At p (fun y => I y ∨ J y) heap := by
  cases bit with
  | false =>
    subst value
    exact ⟨fun _ => False, _, nofun, rfl, ⟨by decide, nofun⟩, nofun, by decide, by decide,
      by decide⟩
  | true =>
    obtain ⟨read, one, new, now⟩ := value
    refine ⟨(· = ptr), _, fun y eq => eq ▸ ⟨now, new⟩, rfl, ⟨read.1, fun i lt => ?_⟩,
      fun i lt => ?_, (by decide : 1 ≤ 520), (by decide : 1 ≤ 1), (by decide : 1 < 2 ^ 63)⟩
    all_goals
      obtain rfl : i = 0 := by change i < 1 at lt; omega
    · exact ⟨read.2 0 (by decide), .inr (BitVec.add_zero _)⟩
    · rw [show ptr + word 0 = ptr from BitVec.add_zero _]
      exact one

end BtcLean.Impl.ISA.Loop
