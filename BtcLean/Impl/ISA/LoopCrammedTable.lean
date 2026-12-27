import BtcLean.Impl.ISA.HandlerNumbers
import BtcLean.Impl.ISA.LoopOverrun
import BtcLean.Impl.ISA.ScriptStackEngine
import BtcLean.Impl.ISA.StackWides

/-!
  # The main stack for an opcode that finds more than 1,000 items

  The proofs of the stack methods for a table that can move describe the main
  stack by its header and its table. The loop describes it by its own cells.
  This module does not depend on the architecture.

  Checked claims:
  * The state of the loop gives the premises of the proofs of the methods.
  * What these proofs show about the memory is what the loop needs.
-/

namespace BtcLean.Impl.ISA.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {j : Job} {v : Visit} {J : Word → Prop} {m heap : Memory} {n d top : Nat}

/-- The main stack and its header as the code of an opcode sees them. -/
theorem Packed.table (c : Crammed j v J m) (g : Poised j v m) (deep : d ≤ v.a.depth)
    (fits : top ≤ v.a.top) : ∃ items : List Item, (∀ x ∈ items, x.At j.p J m) ∧
      1000 < items.length ∧
      ScriptStack.Owned j.p j.H ⟨v.a.sp, d, top⟩ J (j.pl.vm + 288) j.pl.main j.pl.rows m ∧
      ScriptStack.Holds m (j.pl.vm + 288) j.pl.main j.pl.rows items ∧
      GoOwned j.p j.H ⟨v.a.sp, d, top⟩ J (j.pl.vm + 288) 24 m := by
  obtain ⟨items, bytes, stack⟩ := c.stack
  have many := c.many
  rw [bytes, List.length_map] at many
  have stage := g.holds.stage g.frame
  have old := stage.owned g.holds.engine.write deep fits
  have header : GoOwned j.p j.H ⟨v.a.sp, d, top⟩ J (j.pl.vm + 288) 24 m :=
    c.header.enter (g.frame.fewer c.less c.guard) deep fits
  refine ⟨items, stack.2.2.2, many, ?_,
    stage.holds ⟨stack.1, stack.2.1, stack.2.2.1, fun x mem => item_kept (stack.2.2.2 x mem)
      fun x mem => ⟨c.less x mem, rfl⟩⟩, header⟩
  exact { old with
    fixed := ⟨.owned (by simpa [word] using header.piece 0 8 (by decide)),
      .owned (header.piece 16 8 (by decide))⟩
    count := { old.count with apart := fun x mem => old.count.apart x (c.less x mem) }
    array := { old.array with apart := fun x mem => old.array.apart x (c.less x mem) } }

/-- A method that can move its table does not change the depth of the altstack. -/
theorem Packed.alone (c : Crammed j v J m) (g : Poised j v m) (fits : n ≤ 40)
    (spent : GoSpent j.H v.a.sp (ScriptStack.wides (j.pl.vm + 288) j.pl.main j.pl.rows ++
      [(v.a.sp + 8, n)]) j.fee m heap) : readLE heap (j.pl.vm + 328) 8 = 0 := by
  have own := g.holds.owned (j.pl.vm + 328, 8) (by simp [cells, openWords])
  obtain ⟨others, eq, depth, _⟩ := g.holds.altStack
  rw [c.fresh.1] at eq
  rw [List.map_eq_nil_iff.mp eq.symm] at depth
  refine (spent.read own.safe fun r mem => ?_).trans depth
  simp only [ScriptStack.wides, ScriptStack.ranges, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · exact ScriptStack.parts_apart (n := 8) (k := 24) (i := 328) (j := 288) j.pl.vm
      (.inr (by decide)) (by decide)
  · rw [BitVec.add_assoc]
    exact ScriptStack.parts_apart (n := 8) (k := 8) (i := 328) (j := 296) j.pl.vm
      (.inr (by decide)) (by decide)
  · exact (List.pairwise_iff_getElem.mp g.holds.apart 2 5 (by simp [cells, openWords])
      (by simp [cells, openWords]) (by decide)).symm.reads
  · exact own.frame g.frame (off := 8) (by have := g.area.2; omega)

/-- The ranges of a method that can move its table are words that a push may change. -/
theorem Packed.overrun (c : Crammed j v J m) (g : Poised j v m) (fits : n ≤ 40)
    (many : ∃ k, 1000 < k ∧ k < 2 ^ 31 ∧ readLE heap (j.pl.vm + 288 + 8) 8 = word k)
    (spent : GoSpent j.H v.a.sp (ScriptStack.wides (j.pl.vm + 288) j.pl.main j.pl.rows ++
      [(v.a.sp + 8, n)]) j.fee m heap) (err : Word) : Overrun j v m err heap := by
  have alone := c.alone g fits spent
  have spent := spent.wider (fun _ one => one)
    (Nat.le_add_right j.fee (j.hoard v.st.validationWeight v.room))
  obtain ⟨k, many, small, count⟩ := many
  refine ⟨⟨spent.grown, fun x safe away => spent.kept x safe fun r mem => ?_⟩, fun _ =>
    ⟨⟨k, many, small, by rwa [BitVec.add_assoc] at count⟩, alone⟩⟩
  have cells {r : Word × Nat} (mem : r ∈ cells j.pl v.conds v.room j.ctx.sigVersion) :
      Outside [r] x := fun q one => by
    obtain rfl := List.mem_singleton.mp one
    exact away _ (.tail _ (.tail _ mem))
  simp only [ScriptStack.wides, ScriptStack.ranges, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · exact away _ (.tail _ (.head _))
  · exact cells depth_cell _ (by rw [BitVec.add_assoc]; exact .head _)
  · exact cells table_cell _ (.head _)
  · exact (show Inside (v.a.sp + 8, n) (slots v.a.sp) from
      ⟨0, (BitVec.add_zero _).symm, by change 0 + n ≤ 40; omega⟩).outside (away _ (.head _))

end BtcLean.Impl.ISA.Loop
