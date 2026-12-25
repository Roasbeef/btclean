import BtcLean.Impl.ISA.GoSource
import BtcLean.Impl.ISA.RV64.DeletionRunning
import BtcLean.Impl.ISA.RV64.ExecuteMemEqualAny
import BtcLean.Impl.ISA.RV64.MethodTactic

/-!
  # The runtime comparison of bytes in a function of the script stack on RV64

  Go code calls runtime.memequal to compare two ranges of the same length. The
  processor flag for its vector instructions is off.

  Checked claims:
  * The function that compares keeps its frame and learns whether the bytes are
    equal.
-/

namespace BtcLean.Impl.ISA.RV64.Method

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.RV64.Execute (SameBytes memEqualAny vectorFlag)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {lib : Library} {H : GoHeap} {L : Layout} {sp g ret x y : Word}
  {depth cost : Nat} {I : Word → Prop} {start first m : Memory} {l : Fields} {u : State}
  {a b : List UInt8} {post : State → Prop}

/-- The ranges agree exactly if they hold the same bytes. -/
theorem sameBytes_iff (left : Stored x a m) (right : Stored y b m) (even : b.length = a.length) :
    SameBytes m x y a.length ↔ a = b := by
  refine ⟨fun same => List.ext_getElem even.symm fun i lt lt' => ?_, fun eq i lt => ?_⟩
  · have := (left i lt).symm.trans ((same i lt).trans (right i lt'))
    exact UInt8.toBitVec_inj.mp this
  subst eq
  exact (left i lt).trans (right i lt).symm

/-- A run that ends with a return is a checked path. -/
private theorem returned (h : Returns p u post) : CheckedArrives p u post := by
  obtain ⟨before, after, path, _, last, done⟩ := h
  exact ⟨after, path.tail last, done⟩

/-- A function compares two slices. The call goes through a trampoline. -/
theorem Kept.compare (h : Kept p H L sp g depth I start first l cost m)
    (at_ : Enters btcdRV64MemEqualTrampolineBase ret sp g m u)
    (jump : Linked p I start (btcdRV64MemEqualTrampolineBase, btcdRV64MemEqualTrampoline))
    (text : Linked p I start (btcdRV64MemEqualBase, btcdRV64MemEqual))
    (flag : p.readable vectorFlag ∧ I vectorFlag ∧ start vectorFlag = 0)
    (even : ret &&& ~~~1 = ret) (leftAt : u.regs 10 = x) (rightAt : u.regs 11 = y)
    (sizeAt : u.regs 12 = word a.length) (small : a.length < 2 ^ 31)
    (same : b.length = a.length) (left : Span p.readable x a.length)
    (right : Span p.readable y b.length) (lefts : Stored x a m) (rights : Stored y b m)
    (next : ∀ t, Runs ret sp g t → t.regs 10 = (if a = b then 1 else 0) → t.mem = m →
      Served p lib post t) :
    Served p lib post u := by
  have pass : CheckedArrives p u fun t => Enters btcdRV64MemEqualBase ret sp g m t ∧
      ∀ i, i ≠ 31 → t.regs i = u.regs i := by
    have ex := jump.1
    have code := jump.now h.frame
    rw [← at_.mem] at code
    dsimp only at code ex
    refine from_pc at_.run.pc ?_
    rv_block code
    exact ⟨_, .refl, ⟨⟨rfl, at_.run.stack, at_.run.thread⟩, at_.link, at_.mem⟩,
      fun i ne => by simp [Btcd.RiscV.put, ne]⟩
  refine .block pass fun v ⟨at_, regs⟩ => ?_
  have run := returned (memEqualAny (r := v.regs) (a := x) (b := y) (text.now h.frame) text.1 small
    left (same ▸ right) flag.1 ((h.frame.same _ flag.2.1).trans flag.2.2)
    ((regs 10 (by decide)).trans leftAt) ((regs 11 (by decide)).trans rightAt)
    ((regs 12 (by decide)).trans sizeAt) (by rw [at_.link]; exact even))
  rw [← at_.mem] at run
  refine .block (from_pc at_.run.pc run) fun t ⟨pc, r2, r27, mem, bit, answer⟩ => ?_
  refine next t ⟨pc.trans at_.link, r2.trans at_.run.stack, r27.trans at_.run.thread⟩ ?_
    (mem.trans at_.mem)
  rw [at_.mem, sameBytes_iff lefts rights same] at answer
  by_cases eq : a = b
  · rw [ite_eq_left eq]
    exact answer.mpr eq
  rw [ite_eq_right eq]
  exact bit.resolve_right fun one => eq (answer.mp one)

end BtcLean.Impl.ISA.RV64.Method
