import BtcLean.Impl.ISA.X86.LoopExecute
import BtcLean.Impl.ISA.X86.LoopPressedCall

/-!
  # btcd's executeOpcode with more than 1,000 items on x86-64

  Checked claims:
  * If the dispatcher leaves an error or too many items for an opcode that can
    add an item, then executeOpcode does so.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

variable {j : Job} {lib : Library} {d : Nat} {v : Visit} {J : Word → Prop} {s : State}

/-- executeOpcode leaves an error or too many items if the dispatcher does so. -/
theorem execute_pressed (ready : ExecuteReady j lib d)
    (run : Presses j lib btcdAMD64DispatchOpcodeBase dispatchArgs v.op)
    (e : AtDecoded (j.under 80) v s) (c : Crammed j v J s.mem) :
    Served j.p lib (fun t => Back s t ∧ Overrun j v s.mem (t.regs 0) t.mem) s := by
  refine execute_with (post := Overrun j v) ready e
    (fun _ _ _ spent done => Overrun.prepend spent done) (fun mid err heap early => ?_)
    fun mid h same poised rule t enters pass => ?_
  · obtain ⟨after, ⟨e, bad⟩ | idle⟩ := early
    · rw [bad] at after
      exact After.overrun (j := j) (e := e) after
    · rw [c.fresh.2] at idle
      cases idle
  have c1 := Crammed.counted (j := j.under 80)
    { c.touch e.decoded.frame e.decoded.holds same with } h
  have c2 : Crammed j (v.counted j.ctx) J (countStore (j.under 80) v mid) := { c1 with }
  obtain ⟨spent, _, _⟩ := h.marked
  refine (pressed_here (j := j) (n := 72) (args := dispatchArgs) (by decide) poised c2 e.user enters
    (by decide) pass (err := id) fun entered => run _ J t rfl entered).mono
    fun u ⟨run, done, kept⟩ => ⟨run, ?_, Overrun.prepend spent done, J, ?_⟩
  · have deep : j.need + 80 ≤ v.a.depth := poised.area.1
    have wide : Poised j (v.counted j.ctx) (countStore (j.under 80) v mid) :=
      { poised with area := ⟨show j.need ≤ v.a.depth by omega, poised.area.2⟩ }
    exact (Overrun.link wide c2 done).trans (link_spent h.frame h.area.2 h.holds.owned spent)
  · exact j.steady _ _ _ u.mem c2.extra fun x mem => ⟨mem, kept x mem⟩

end BtcLean.Impl.ISA.X86.Loop
