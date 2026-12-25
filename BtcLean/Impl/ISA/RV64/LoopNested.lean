import BtcLean.Impl.ISA.LoopChain
import BtcLean.Impl.ISA.LoopLanded
import BtcLean.Impl.ISA.LoopLink
import BtcLean.Impl.ISA.RV64.LoopLeaf

/-!
  # An opcode function of btcd that calls another one on RV64

  The caller has a frame of `k` bytes at `v.a.sp - word k`.

  Checked claims:
  * A function that keeps to the contract below the frame gives a result for the
    caller, and it keeps the link and the known words of the caller.
-/

namespace BtcLean.Impl.ISA.RV64.Loop

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (record word)

variable {j : Job} {lib : Library} {v : Visit} {fn : Word} {args : Args} {rule : StackRule}
  {t : State} {k : Nat} {m heap : Memory} {res : Except Script.ScriptError (List (List UInt8))}
  {err : Word}

/-- A function on the main stack keeps the link that its caller saved. -/
theorem _root_.BtcLean.Impl.ISA.Loop.StackAfter.link (h : Given j v m)
    (done : StackAfter j v m res err heap) : readLE heap v.a.sp 8 = readLE m v.a.sp 8 :=
  After.link (out := .error .verify) (err := 1) h
    ⟨stack_wide done.1, (by decide : (1 : Word) ≠ 0)⟩

/-- The function that the caller calls from its frame does what `rule` says. -/
theorem nested_call (given : Given (j.under k) v m) (pc : t.pc = fn)
    (even : t.regs 1 &&& ~~~1 = t.regs 1) (stack : t.regs 2 = v.a.sp - word k)
    (thread : t.regs 27 = v.g) (writes : Changes [(v.a.sp - word k, k), slots v.a.sp] m t.mem)
    (size : 48 ≤ k) (eight : k % 8 = 0)
    (pass : args j.pl.vm (record btcdRV64OpcodesBase v.op) v.data t.regs)
    (run : StackRuns j lib fn args v.op rule) :
    Served j.p lib (fun u => Back t u ∧
      StackAfter (j.under k) v m (rule v.data.bytes v.st.stack) (u.regs 10) u.mem ∧
      readLE u.mem (v.a.sp - word k) 8 = readLE t.mem (v.a.sp - word k) 8 ∧
      ∀ off n, 48 ≤ off → off + n ≤ k + 48 →
        readLE u.mem (v.a.sp - word k + word off) n =
          readLE t.mem (v.a.sp - word k + word off) n) t := by
  have deep : j.need + k ≤ v.a.depth := given.area.1
  have top := given.area.2
  have same := area_writes given.frame.held (by omega) (by omega) writes
  have lower := given.lower same eight
  have entered : Entered j (v.lower k) fn args t := ⟨pc, even, stack, thread, pass, lower⟩
  refine (run (v.lower k) t rfl entered).mono fun u ⟨back, done⟩ => ?_
  have raised := StackAfter.raise given size writes done
  have link := StackAfter.link lower done
  refine ⟨back, raised, link, fun off n least most => ?_⟩
  refine spent_frame (given.touch same).frame size (by omega) done.1 (fun x hit => ?_) least
    (by rw [top]; exact most)
  intro r mem
  by_contra! inside
  obtain ⟨o, lt, rfl⟩ := Hits.offset (r := r) inside
  exact hit ((given.holds.owned r (stack_cell mem)).off.2 o lt)

end BtcLean.Impl.ISA.RV64.Loop
