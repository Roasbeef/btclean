import BtcLean.Impl.ISA.LoopChange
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
    refine ⟨nil, J, v.conds, v.room, fresh, ?_⟩
    have H0 := g.holds
    have top : 48 ≤ v.a.top := g.area.2.ge
    have same := H0.inputs (J := J) g.frame top wide
    have keep {i : Nat} {q : Word × Nat}
        (at_ : (cells j.pl v.conds v.room j.ctx.sigVersion)[i]? = some q) (ne : i ∉ [1, 5]) :=
      H0.others g.frame top spent [1, 5] (listed _ _ _ _) at_ ne
    have word8 {i : Nat} {b : Word}
        (at_ : (cells j.pl v.conds v.room j.ctx.sigVersion)[i]? = some (b, 8))
        (ne : i ∉ [1, 5]) : readLE heap b 8 = readLE m b 8 :=
      read_first (keep at_ ne).1 (keep at_ ne).2 le_rfl
    obtain ⟨alts, eq, alt⟩ := H0.altStack
    have altAt := keep (i := 6) rfl (by decide)
    have record := keep (i := 3) rfl (by decide)
    have field (off k : Nat) (fits : off + k ≤ 24) :
        readLE heap (j.pl.vm + word (352 + off)) k = readLE m (j.pl.vm + word (352 + off)) k := by
      have := read_part record.1 record.2 (off := off) (k := k) fits
      rwa [show j.pl.vm + 352 + word off = j.pl.vm + word (352 + off) by
        rw [BitVec.add_assoc]; congr 1; exact (BitVec.ofNat_add 352 off).symm] at this
    have array := keep (i := 7) rfl (by decide)
    exact {
      owned := fun r mem => owned_joined (H0.owned r mem) spent.grown fun x new => (fresh x new).2
      apart := H0.apart
      engine := H0.engine.kept same
      stack := ⟨items, rfl, stack⟩
      altStack := ⟨alts, eq, stacked_kept alt same (word8 (i := 2) rfl (by decide)) altAt.1 altAt.2⟩
      record := ⟨(field 0 8 (by decide)).trans H0.record.1,
        (field 8 8 (by decide)).trans H0.record.2.1, (field 16 8 (by decide)).trans H0.record.2.2⟩
      conditions := ⟨H0.conditions.1, H0.conditions.2.1, H0.conditions.2.2.1,
        conds_kept H0.conditions.2.2.2 array.1 H0.conditions.2.1 array.2⟩
      count := ⟨(word8 (i := 4) rfl (by decide)).trans H0.count.1, H0.count.2⟩
      separator := ⟨(word8 (i := 0) rfl (by decide)).trans H0.separator.1, H0.separator.2⟩
      tap := tap_kept H0.tap same fun r mem => by
        obtain ⟨i, eq⟩ := List.mem_iff_getElem?.mp mem
        have at_ : (cells j.pl v.conds v.room j.ctx.sigVersion)[8 + i]? = some r := by
          unfold cells
          rw [List.getElem?_append_right (by simp [openWords])]
          simpa [openWords] using eq
        have := keep at_ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
        exact read_first this.1 this.2 le_rfl }

end BtcLean.Impl.ISA.Loop
