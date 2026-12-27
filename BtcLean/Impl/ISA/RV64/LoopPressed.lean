import BtcLean.Impl.ISA.LoopCrammedTable
import BtcLean.Impl.ISA.RV64.LoopOpcode
import BtcLean.Impl.ISA.RV64.MethodEnters
import BtcLean.Impl.ISA.RV64.MethodRoam

/-!
  # An opcode function that finds more than 1,000 items on RV64

  Checked claims:
  * The state at the entry gives the premises of the proofs for a table that can
    move.
  * What these proofs show about the memory is what the loop needs.
  * If the loop calls a function that leaves an error or too many items, then
    the caller gets this result for its own memory.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64.Method (Enters Overfull)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (record word)

/-- The state at the first instruction of a function if the stack has more items than the
limit. The inputs `J` do not contain the header of the main stack. -/
structure Pressed (j : Job) (v : Visit) (J : Word → Prop) (base : Word) (args : Args) (s : State) :
    Prop where
  /-- Execution is at the entry, with the stack pointer and the goroutine. -/
  run : Method.Runs base v.a.sp v.g s
  /-- The return link is even. -/
  even : s.regs 1 &&& ~~~1 = s.regs 1
  /-- The arguments. -/
  args : args j.pl.vm (record btcdRV64OpcodesBase v.op) v.data s.regs
  /-- The contract of the loop without the room. -/
  poised : Poised j v s.mem
  /-- The premises for the many items. -/
  crammed : Crammed j v J s.mem

/-- What the loop needs from the function of an opcode if the stack has more items than the
limit: it returns an error or leaves more items than the limit. -/
def Presses (j : Job) (lib : Library) (base : Word) (args : Args) (op : UInt8) : Prop :=
  ∀ (v : Visit) (J : Word → Prop) (s : State), v.op = op → Pressed j v J base args s →
    Served j.p lib (fun t => Back s t ∧ Overrun j v s.mem (t.regs 10) t.mem) s

variable {j : Job} {lib : Library} {v : Visit} {J : Word → Prop} {n : Nat} {base fn ret : Word}
  {image : Array (BitVec 8)} {args : Args} {m heap : Memory} {s t : State}

/-- The state of the loop gives the premises of a proof for a table that can move. -/
theorem Pressed.opened (e : Pressed j v J base args s) (text : Linked j.p J s.mem (base, image))
    (fits : 8 + n ≤ 48) : ∃ items : List Item, (∀ x ∈ items, x.At j.p J s.mem) ∧
      1000 < items.length ∧ GoEnter j.p j.H j.need (8 + n) base image J s.mem s ∧
      ScriptStack.Owned j.p j.H ⟨s.regs 2, j.need, 8 + n⟩ J (j.pl.vm + 288) j.pl.main j.pl.rows
        s.mem ∧
      ScriptStack.Holds s.mem (j.pl.vm + 288) j.pl.main j.pl.rows items ∧
      GoOwned j.p j.H ⟨s.regs 2, j.need, 8 + n⟩ J (j.pl.vm + 288) 24 s.mem := by
  have g := e.poised
  have c := e.crammed
  have top := g.area.2
  have fits' : 8 + n ≤ v.a.top := by omega
  obtain ⟨items, seen, many, owned, holds, header⟩ := c.table g g.area.1 fits'
  rw [e.run.stack]
  exact ⟨items, seen, many, ⟨e.run.pc, text.2.2, e.even, by
    rw [e.run.stack, e.run.thread]
    exact (g.frame.fewer c.less c.guard).enter g.area.1 fits'⟩, owned, holds, header⟩

/-- What the proof of a method shows is what the loop needs. -/
theorem _root_.BtcLean.Impl.ISA.RV64.Method.Overfull.spent
    (h : Overfull j.H v.a.sp (j.pl.vm + 288) j.pl.main j.pl.rows n j.fee m heap) (fits : n ≤ 40)
    (g : Poised j v m) (c : Crammed j v J m) (err : Word) : Overrun j v m err heap :=
  c.overrun g fits h.1 h.2 err

/-- A routine with a frame of `n` bytes calls a function, and the function leaves an error or too
many items. -/
theorem pressed_here (large : 48 ≤ n ∧ n % 8 = 0) (poised : Poised (j.under n) v m)
    (crammed : Crammed j v J m) (enters : Enters fn ret (v.a.sp - word n) v.g m t)
    (even : ret &&& ~~~1 = ret)
    (pass : args j.pl.vm (record btcdRV64OpcodesBase v.op) v.data t.regs) {err : Word → Word}
    (run : Pressed j (v.lower n) J fn args t → Served j.p lib (fun u => Back t u ∧
      Overrun j (v.lower n) t.mem (err (u.regs 10)) u.mem) t) :
    Served j.p lib (fun u => Method.Runs ret (v.a.sp - word n) v.g u ∧
      Overrun j v m (err (u.regs 10)) u.mem ∧
      readLE u.mem (v.a.sp - word n) 8 = readLE m (v.a.sp - word n) 8 ∧
      ∀ x, J x → u.mem x = m x) t := by
  obtain ⟨at_, link, rfl⟩ := enters
  have lower : Poised j (v.lower n) t.mem := poised.lower (fun _ _ => rfl) large.2
  have crammed' : Crammed j (v.lower n) J t.mem := crammed.lower poised fun _ _ => rfl
  refine (run {
    run := at_
    even := by rwa [link]
    args := pass
    poised := lower
    crammed := crammed' }).mono fun u ⟨back, done⟩ => ?_
  have all : Overrun j v t.mem (err (u.regs 10)) u.mem :=
    Overrun.raise (j := j) poised large.1 .refl done
  have kept := Overrun.link (j := j) (v := v.lower n) lower crammed' done
  exact ⟨⟨back.1.trans link, back.2.1.trans at_.stack, back.2.2.trans at_.thread⟩, all, kept,
    Overrun.inputs (j := j) lower crammed' done⟩

end BtcLean.Impl.ISA.RV64.Loop
