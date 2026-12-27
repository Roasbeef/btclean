import BtcLean.Impl.ISA.LoopCrowd
import BtcLean.Impl.ISA.LoopWrap
import BtcLean.Impl.ISA.X86.LoopPressedExecute
import BtcLean.Impl.ISA.X86.LoopStep

/-!
  # btcd's Step with more than 1,000 items on x86-64

  Checked claims:
  * If a script starts with more than 1,000 items and its first opcode can add
    an item, then Step returns an error, as the Script rule says.
  * Step changes only the words of the loop and the header of the main stack.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (Token)
open Stepping

set_option maxRecDepth 65536

variable {j : Job} {lib : Library} {w : Turn} {J : Word → Prop} {m : Memory} {s : State} {t : Token}
  {rest : List UInt8} {bulk d : Nat}

/-- executeOpcode leaves an error or too many items for every opcode that can add an item. One
opcode may take `bulk` from the heap, because the table of the main stack can move. -/
def Pressing (j : Job) (lib : Library) (bulk : Nat) : Prop :=
  ∀ (v : Visit) (J : Word → Prop) (s : State), adds v.op ≠ 0 → AtDecoded (j.pay bulk) v s →
    Crammed (j.pay bulk) v J s.mem →
    Served j.p lib (fun t => Back s t ∧ Overrun (j.pay bulk) v s.mem (t.regs 0) t.mem) s

/-- Step returned an error after an opcode that found too many items. The table of the main stack
may have moved. -/
def Overturns (j : Job) (w : Turn) (s t : State) : Prop :=
  Stepping.Refused w.a.sp w.g (readLE s.mem w.a.sp 8) t ∧ ∃ cost, GoSpent j.H w.a.sp
    (loopWords w.a.sp j.pl.vm ++ pushWords j w.conds w.room) cost s.mem t.mem

/-- Step returns an error if there are too many items and the opcode can add one. -/
theorem step_pressed (code : ∀ I m, j.extra I m → StepCode j.p I m)
    (error : ∀ I m, j.extra I m → ErrorCode j.p lib j.H d I m) (runs : Pressing j lib bulk)
    (deep : 112 ≤ j.need ∧ d ≤ j.need) (few : j.pl.count < 2 ^ 63) (h : AtCall j w s)
    (c : Packed j w.a w.g w.I w.st J s.mem) (some' : adds t.opcode ≠ 0)
    (room : bulk + j.hoard w.st.validationWeight w.room + j.H.charge 24 ≤ j.H.room s.mem)
    (lt : w.pos < j.ctx.script.length)
    (read : Token.read j.ctx.script[w.pos] (j.ctx.script.drop (w.pos + 1)) = some (t, rest)) :
    Served j.p lib (fun u =>
      (∃ e, Script.Interpreter.step j.ctx t (w.pos + t.byteSize) w.st = .error e) ∧
        Overturns j w s u) s := by
  have ready := h.primed
  have low : j.need + 256 ≤ w.a.depth := ready.area.1
  have top : 16 ≤ w.a.top := ready.area.2
  have user := h.user
  refine .block (step_calls code deep.1 few h lt read) fun x r => ?_
  have there := r.entry.decoded
  have total := r.spent
  have crammed : Crammed j (w.fetched j 256 t) J x.mem := c.fetched ready (by decide) total
  have space : j.H.room s.mem ≤ j.H.room x.mem := by simpa using total.grown.room
  have rich : bulk + j.hoard w.st.validationWeight w.room ≤ j.H.room x.mem := by omega
  have at_ : AtDecoded (j.pay bulk) (w.fetched j 256 t) x := { r.entry with
    decoded := { there with rich := rich } }
  refine (runs _ J _ some' at_ { crammed with }).bind fun o ⟨back, over⟩ => ?_
  obtain ⟨_, _, frame2, holds2⟩ := ready.holds.between ready.frame top total
  have own : ∀ q ∈ pushWords j w.conds w.room, GoOwned j.p j.H w.a J q.1 q.2 x.mem := by
    intro q mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact c.header.after total.grown
    · exact { holds2.owned q mem with
        apart := fun y one => (holds2.owned q mem).apart y (c.less y one) }
  have clear := owned_outside own
  obtain ⟨run3, keeps3⟩ := r.returns h back over.1 clear
  have moved : GoSpent j.H w.a.sp (loopWords w.a.sp j.pl.vm ++ pushWords j w.conds w.room)
      (bulk + j.hoard w.st.validationWeight w.room) s.mem o.mem :=
    spent_stretch ready (by decide) total over.1
  have frame := ready.frame.fewer c.less c.guard
  have spare : ∀ y, J y →
      Outside (loopWords w.a.sp j.pl.vm ++ pushWords j w.conds w.room) y := fun y mem q one => by
    have steps := ready.holds.steps
    rcases List.mem_append.mp one with one | one
    · exact outside_steps (a := w.a) (pl := j.pl)
        (frame.held.off_high (frame.off y mem) (by omega))
        (Nat.not_lt.mpr (steps.1.apart y (c.less y mem))) (Nat.not_lt.mpr
          (Nat.le_trans (show 88 ≤ 112 by decide) (steps.2.apart y (c.less y mem)))) q one
    · exact (own q one).apart y mem
  have frame3 := (moved.frame frame spare).rebase
  have extra3 : j.extra J o.mem := j.steady _ _ _ o.mem c.extra fun y mem =>
    ⟨mem, moved.kept y (frame.safe y mem) (spare y mem)⟩
  have code3 := code _ _ extra3
  have area : UserSpan j.p.readable (w.a.sp - word 248) 264 := by
    have low := frame2.callee (k := 248) (d := w.a.depth - 248) (top := 264) (by omega) (by omega)
      rfl
    exact user.read (low.held.base low.held.read)
  have home : w.a.sp - word 248 + word 256 = w.a.sp + 8 := by
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have wrong := crowded_step (j := j) (k := 256) some' c.fresh.2 c.many
  by_cases bad : o.regs 0 = 0
  · obtain ⟨⟨n, many, small, depth⟩, alone⟩ := over.2 bad
    refine Served.block (exceeds (k := 0) code3.step.2.2 code3.step.1 user run3 bad area keeps3.2.2
      ready.holds.engine.read depth alone (by omega) (by omega)) fun y ⟨run4, mem4⟩ => ?_
    have link : readLE o.mem w.a.sp 8 = readLE s.mem w.a.sp 8 := by
      have := keeps3.1
      rwa [show w.a.sp - word 248 + word 248 = w.a.sp from BitVec.sub_add_cancel _ _] at this
    have used := moved.grown.room
    rw [← mem4] at link frame3 extra3 moved used
    refine (fails (code _ _ extra3).step (error _ _ extra3) user frame3 (by omega) top
      large_fills large_ends (by decide) run4 (by rw [link]; exact h.canonical)
      (by omega)).mono fun z ⟨bad, spent⟩ => ?_
    rw [link] at bad
    exact ⟨wrong, bad, _, moved.trans (spent.wider (fun r mem => by
      obtain rfl := List.mem_singleton.mp mem
      exact List.mem_append_left _ (.head _)) le_rfl)⟩
  · refine Served.block (stops code3.step.2.2 code3.step.1 run3 bad area (by
      rw [keeps3.1]
      exact h.canonical)) fun y ⟨run4, err, mem4⟩ => .done ⟨wrong, ⟨?_, ?_⟩,
      bulk + j.hoard w.st.validationWeight w.room, ?_⟩
    · rwa [keeps3.1, home] at run4
    · rw [err]
      exact bad
    · rw [mem4]
      exact moved

end BtcLean.Impl.ISA.X86.Loop
