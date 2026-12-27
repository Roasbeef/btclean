import BtcLean.Impl.ISA.LoopChange
import BtcLean.Impl.ISA.LoopGiven
import BtcLean.Impl.ISA.LoopRebuild

/-!
  # Stores to the cells of the script loop

  Some opcodes only store to a few words of the engine. This module says what
  such stores leave alone. It does not depend on the architecture.

  Checked claims:
  * Different cells do not overlap.
  * Stores to listed cells keep the inputs and the other cells, and they take
    nothing from the heap.
  * A function whose changes are such stores meets the contract if the memory
    holds the new state of the rule.
-/

namespace BtcLean.Impl.ISA.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (ExecState)

variable {j : Job} {v : Visit} {m heap : Memory} {changed : List (Word × Nat)} {new : ExecState}

/-- Two cells with different numbers are apart. -/
theorem Given.cells_apart (h : Given j v m) {i k : Nat} {q r : Word × Nat}
    (one : (cells j.pl v.conds v.room j.ctx.sigVersion)[i]? = some q)
    (two : (cells j.pl v.conds v.room j.ctx.sigVersion)[k]? = some r) (ne : i ≠ k) :
    Apart q r := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp one
  obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp two
  exact h.holds.cell_apart hi hk ne

/-- What stores to listed cells leave alone. The list `C` has the numbers of the
cells. -/
theorem Holds.touched {p : RV64.Permissions} {H : GoHeap} {a : StackArea} {g conds : Word}
    {I : Word → Prop} {ctx : Script.Context} {pl : Place} {room : Nat} {st : ExecState}
    (h : Holds p H a I ctx pl conds room st m) (f : GoFrame p H a g I m m) (top : 48 ≤ a.top)
    (C : List Nat)
    (listed : ∀ r ∈ changed, ∃ k ∈ C, (cells pl conds room ctx.sigVersion)[k]? = some r)
    (writes : Changes changed m heap) :
    GoSpent H a.sp (slots a.sp :: cells pl conds room ctx.sigVersion) 0 m heap ∧
      Calm p H a I I pl.vm m heap ∧
      (∀ i q, (cells pl conds room ctx.sigVersion)[i]? = some q → i ∉ C →
        ∀ x, Hits q x → heap x = m x) ∧
      ∀ r ∈ cells pl conds room ctx.sigVersion, GoOwned p H a I r.1 r.2 heap := by
  have own : ∀ r ∈ changed, GoOwned p H a I r.1 r.2 m := fun r mem => by
    obtain ⟨k, _, at_⟩ := listed r mem
    exact h.owned r (List.mem_of_getElem? at_)
  have spent : GoSpent H a.sp (slots a.sp :: changed) 0 m heap := by
    refine .plain (fun x mine => writes x fun r mem => ?_) fun x _ away => writes x fun r mem =>
      away r (.tail _ mem)
    by_contra! inside
    have bad := ((own r mem).safe.2 _ inside).user
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at bad
    exact bad mine
  have wide := spent.wider (qs := slots a.sp :: cells pl conds room ctx.sigVersion)
    (fun r mem => (List.mem_cons.mp mem).elim (fun e => e ▸ .head _) fun mem => by
      obtain ⟨k, _, at_⟩ := listed r mem
      exact .tail _ (List.mem_of_getElem? at_)) le_rfl
  exact ⟨wide, ⟨fun x mem => ⟨mem, writes x fun r one => (own r one).apart x mem⟩, fun r mem =>
      ⟨(h.still r mem).after spent.grown, h.quiet f top wide r mem⟩⟩,
    fun i q at_ ne => (h.others f top spent C listed at_ ne).1,
    fun r mem => (h.owned r mem).after spent.grown⟩

/-- The same at the entry of an opcode function. -/
theorem Given.touched (h : Given j v m) (C : List Nat)
    (listed : ∀ r ∈ changed, ∃ k ∈ C,
      (cells j.pl v.conds v.room j.ctx.sigVersion)[k]? = some r)
    (writes : Changes changed m heap) :
    GoSpent j.H v.a.sp (slots v.a.sp :: cells j.pl v.conds v.room j.ctx.sigVersion) j.fee m heap ∧
      Calm j.p j.H v.a v.I v.I j.pl.vm m heap ∧
      (∀ i q, (cells j.pl v.conds v.room j.ctx.sigVersion)[i]? = some q → i ∉ C →
        ∀ x, Hits q x → heap x = m x) ∧
      ∀ r ∈ cells j.pl v.conds v.room j.ctx.sigVersion,
        GoOwned j.p j.H v.a v.I r.1 r.2 heap := by
  obtain ⟨spent, rest⟩ := h.holds.touched h.frame h.area.2.ge C listed writes
  exact ⟨spent.wider (fun _ mem => mem) (Nat.zero_le _), rest⟩

/-- The result of a function that returns nil, if no new bytes become inputs, the array of the
open conditionals stays and the signature budget stays. -/
theorem Given.finish (spent : GoSpent j.H v.a.sp
      (slots v.a.sp :: cells j.pl v.conds v.room j.ctx.sigVersion) j.fee m heap)
    (holds : Holds j.p j.H v.a v.I j.ctx j.pl v.conds v.room new heap)
    (weight : new.validationWeight = v.st.validationWeight := by rfl) :
    After j v m (.ok new) 0 heap := by
  refine After.fine (J := fun _ => False) spent rfl (fun _ h => h.elim) weight ?_
  have same : (fun x => v.I x ∨ False) = v.I := funext fun _ => or_false _
  rw [same]
  exact holds

end BtcLean.Impl.ISA.Loop
