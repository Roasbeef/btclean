import BtcLean.Impl.ISA.LoopOverrun
import BtcLean.Impl.ISA.X86.LoopOpcode
import BtcLean.Impl.ISA.X86.StackEntry
import BtcLean.Impl.ISA.X86.StackRoam

/-!
  # An opcode function that finds more than 1,000 items on x86-64

  Checked claims:
  * The state at the entry gives the premises of the proofs for a table that can
    move.
  * What these proofs show about the memory is what the loop needs.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (record word)

/-- The state at the first instruction of a function if the stack has more items than the
limit. The inputs `J` do not contain the header of the main stack. -/
structure Pressed (j : Job) (v : Visit) (J : Word → Prop) (base : Word) (args : Args) (s : State) :
    Prop where
  /-- Execution is at the entry, with the stack pointer and the goroutine. -/
  run : Runs base v.a.sp v.g s
  /-- The return address is canonical. -/
  canonical : (readLE s.mem v.a.sp 8).toNat < 2 ^ 47
  /-- The permitted addresses are user addresses. -/
  user : Canonical j.p
  /-- The arguments. -/
  args : args j.pl.vm (record btcdAMD64OpcodesBase v.op) v.data s.regs
  /-- The contract of the loop without the room. -/
  poised : Poised j v s.mem
  /-- The premises for the many items. -/
  crammed : Crammed j v J s.mem

/-- What the loop needs from the function of an opcode if the stack has more items than the
limit: it returns an error or leaves more items than the limit. -/
def Presses (j : Job) (lib : Library) (base : Word) (args : Args) (op : UInt8) : Prop :=
  ∀ (v : Visit) (J : Word → Prop) (s : State), v.op = op → Pressed j v J base args s →
    Served j.p lib (fun t => Back s t ∧ Overrun j v s.mem (t.regs 0) t.mem) s

variable {j : Job} {v : Visit} {J : Word → Prop} {n : Nat} {base : Word}
  {image : Array (BitVec 8)} {args : Args} {m heap : Memory} {s : State}

/-- The main stack and its header as the code of an opcode sees them. -/
theorem Packed.table {d top : Nat} (c : Crammed j v J m) (g : Poised j v m) (deep : d ≤ v.a.depth)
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

/-- The state of the loop gives the premises of a proof for a table that can move. -/
theorem Pressed.opened (e : Pressed j v J base args s) (text : Linked j.p J s.mem (base, image))
    (fits : 8 + n ≤ 48) : ∃ items : List Item, (∀ x ∈ items, x.At j.p J s.mem) ∧
      1000 < items.length ∧ GoEnter j.p j.H j.need (8 + n) base image J s.mem s ∧
      ScriptStack.Owned j.p j.H ⟨s.regs 4, j.need, 8 + n⟩ J (j.pl.vm + 288) j.pl.main j.pl.rows
        s.mem ∧
      ScriptStack.Holds s.mem (j.pl.vm + 288) j.pl.main j.pl.rows items ∧
      GoOwned j.p j.H ⟨s.regs 4, j.need, 8 + n⟩ J (j.pl.vm + 288) 24 s.mem := by
  have g := e.poised
  have c := e.crammed
  have top := g.area.2
  have fits' : 8 + n ≤ v.a.top := by omega
  obtain ⟨items, seen, many, owned, holds, header⟩ := Packed.table c g g.area.1 fits'
  rw [e.run.stack]
  exact ⟨items, seen, many, ⟨by rw [e.run.stack, e.run.thread]; exact e.run, text.2.2,
    by rw [e.run.stack]; exact e.canonical, by
      rw [e.run.stack, e.run.thread]
      exact (g.frame.fewer c.less c.guard).enter g.area.1 fits'⟩, owned, holds, header⟩

/-- A method that can move its table does not change the depth of the altstack. -/
theorem Overfull.alone (h : Overfull j.p j.H v.a.sp (j.pl.vm + 288) j.pl.main j.pl.rows n j.fee m
    heap) (fits : n ≤ 40) (g : Poised j v m) (c : Crammed j v J m) :
    readLE heap (j.pl.vm + 328) 8 = 0 := by
  have own := g.holds.owned (j.pl.vm + 328, 8) (by simp [cells, openWords])
  obtain ⟨others, eq, depth, _⟩ := g.holds.altStack
  rw [c.fresh.1] at eq
  rw [List.map_eq_nil_iff.mp eq.symm] at depth
  refine (h.2.read own.safe fun r mem => ?_).trans depth
  simp only [wides, ScriptStack.ranges, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at mem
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
theorem Overfull.spent (h : Overfull j.p j.H v.a.sp (j.pl.vm + 288) j.pl.main j.pl.rows n j.fee m
    heap) (fits : n ≤ 40) (g : Poised j v m) (c : Crammed j v J m) (err : Word) :
    Overrun j v m err heap := by
  have alone := Overfull.alone h fits g c
  obtain ⟨⟨k, many, small, count⟩, effect⟩ := h
  refine ⟨⟨effect.grown, fun x safe away => effect.kept x safe fun r mem => ?_⟩, fun _ =>
    ⟨⟨k, many, small, by rwa [BitVec.add_assoc] at count⟩, alone⟩⟩
  have cells {r : Word × Nat} (mem : r ∈ cells j.pl v.conds v.room j.ctx.sigVersion) :
      Outside [r] x := fun q one => by
    obtain rfl := List.mem_singleton.mp one
    exact away _ (.tail _ (.tail _ mem))
  simp only [wides, ScriptStack.ranges, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · exact away _ (.tail _ (.head _))
  · exact cells depth_cell _ (by rw [BitVec.add_assoc]; exact .head _)
  · exact cells table_cell _ (.head _)
  · exact (show Inside (v.a.sp + 8, n) (slots v.a.sp) from
      ⟨0, (BitVec.add_zero _).symm, by change 0 + n ≤ 40; omega⟩).outside (away _ (.head _))

end BtcLean.Impl.ISA.X86.Loop
