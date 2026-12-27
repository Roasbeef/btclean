import BtcLean.Impl.ISA.GoSpentFrame
import BtcLean.Impl.ISA.LoopWrap
import BtcLean.Impl.ISA.ScriptStackEngine
import BtcLean.Impl.ISA.X86.AbstractRun

/-!
  # A call of btcd's abstractVerify on x86-64

  The opcodes with a VERIFY form call abstractVerify after their own work. This
  gives its result in terms of the main stack of the engine, as on RV64.

  Checked claims:
  * With a true item on top, abstractVerify returns nil and leaves the other
    items.
  * With a false item or an empty stack it returns an error.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Handler (Ground Items Verified)
open BtcLean.Impl.ISA.Loop (slots)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.ScriptStack (ranges)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (castToBool)

variable {G : Ground} {a : StackArea} {lib : Library} {d cost : Nat} {items : List Item}
  {s : State}

/-- abstractVerify takes a Boolean value off the main stack and fails if it is
not true. -/
theorem verify_called (needs : VerifyNeeds G.p lib G.H d G.I G.start)
    (named : Named G.p G.I G.start (s.regs 0)) (first : G.start = s.mem)
    (stage : Handler.Stage G a s.mem) (write : Span G.p.writable G.vm 440)
    (st : Items G items s.mem) (run : Runs btcdAMD64AbstractVerifyBase a.sp G.g s)
    (canonical : (readLE s.mem a.sp 8).toNat < 2 ^ 47) (self : s.regs 3 = G.vm)
    (deep : 256 + d ≤ a.depth ∧ 320 ≤ a.depth) (top : a.top = 48)
    (enough : G.H.charge ((readLE G.start (s.regs 0 + 16) 8).toNat + 7) + G.H.charge 24 ≤ cost)
    (room : cost ≤ G.H.room s.mem) :
    Served G.p lib (fun t => Back s t ∧ Verified G items (t.regs 0) t.mem ∧
      GoSpent G.H a.sp [slots a.sp, (G.vm + 296, 8), (G.main, 24 * G.rows)] cost s.mem t.mem) s :=
        by
  have frame : GoFrame G.p G.H ⟨s.regs 4, a.depth, 32⟩ (s.regs 14) G.I G.start s.mem := by
    rw [run.stack, run.thread]
    exact stage.frame.enter le_rfl (by omega)
  refine (AbstractVerify.verify_run (depth := a.depth) (stk := G.vm + 288) (main := G.main)
    (slots := G.rows) (xs := items) (fee := cost)
    { run := by rw [run.stack, run.thread]; exact run
      loaded := needs.code.now frame
      canonical := by rwa [run.stack]
      frame := frame } needs named deep (by rw [self])
    (by rw [self]; simpa using stage.read.field 0 1 (by decide))
    (by rw [run.stack]; exact stage.owned write le_rfl (by omega)) (stage.holds st)
    (fun x mem => by rw [first]; exact st.2.2.2 x mem) enough room).mono
    fun t ⟨back, out, effect⟩ => ?_
  rw [run.stack] at effect
  have spent : GoSpent G.H a.sp (ranges (G.vm + 288) G.main G.rows ++ [(a.sp + 8, 24)]) cost s.mem
    t.mem := ⟨effect.grown, effect.kept⟩
  refine ⟨back, ?_, spent.mono fun q mem => ?_⟩
  · cases items with
    | nil => exact out.ne_nil
    | cons x rest =>
      by_cases value : castToBool x.bytes
      · rw [AbstractVerify.Outcome, ite_eq_left value] at out
        rw [Verified, ite_eq_left value]
        exact ⟨out.1, stage.moved st (fun _ mem => .tail _ mem) out.2.2 spent (by omega)⟩
      rw [AbstractVerify.Outcome, ite_eq_right value] at out
      rw [Verified, ite_eq_right value, out.1]
      decide
  · rw [ranges, show G.vm + 288 + 8 = G.vm + 296 by bv_decide] at mem
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false]
      at mem
    rcases mem with rfl | rfl | rfl
    · exact ⟨_, .tail _ (.head _), .refl _⟩
    · exact ⟨_, .tail _ (.tail _ (.head _)), .refl _⟩
    exact ⟨_, .head _, 0, (BitVec.add_zero _).symm, by change 0 + 24 ≤ 40; decide⟩

end BtcLean.Impl.ISA.X86
