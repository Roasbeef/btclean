import BtcLean.Impl.ISA.RV64.GoEnter
import BtcLean.Impl.ISA.RV64.Tactic

/-!
  # The registers of a stack method on RV64

  Between two calls a Go routine relies on the program counter, the stack
  pointer and the goroutine in register 27. A call passes the return address in
  register 1.

  Checked claims:
  * Two blocks in a row are one checked path.
  * After a call the caller has its stack pointer back.
-/

namespace BtcLean.Impl.ISA.RV64.Method

open BtcLean.Impl.Btcd.RiscV (Word Memory State)

/-- The registers that a Go routine keeps between two calls. -/
structure Runs (pc sp g : Word) (s : State) : Prop where
  /-- The program counter. -/
  pc : s.pc = pc
  /-- The stack pointer. -/
  stack : s.regs 2 = sp
  /-- The goroutine. -/
  thread : s.regs 27 = g

/-- A call from the frame `sp` to `base` with the return address `ret`. -/
structure Enters (base ret sp g : Word) (m : Memory) (u : State) : Prop where
  /-- Execution is at the entry. -/
  run : Runs base sp g u
  /-- The return address. -/
  link : u.regs 1 = ret
  /-- A call does not write to the memory. -/
  mem : u.mem = m

variable {p : Permissions} {H : GoHeap} {I : Word → Prop} {start m : Memory} {s t u : State}
  {post mid : State → Prop} {sp g base ret : Word} {depth top d slots : Nat}
  {code : Array (BitVec 8)}

/-- A block that starts at a known counter. -/
theorem from_pc {a : Word} (at_ : s.pc = a) (run : CheckedArrives p ⟨a, s.regs, s.mem⟩ post) :
    CheckedArrives p s post := by
  obtain ⟨pc, r, m⟩ := s
  obtain rfl : pc = a := at_
  exact run

/-- Two checked paths in a row. -/
theorem arrives_bind (h : CheckedArrives p s mid) (next : ∀ t, mid t → CheckedArrives p t post) :
    CheckedArrives p s post := by
  obtain ⟨t, path, ok⟩ := h
  obtain ⟨u, rest, done⟩ := next t ok
  exact ⟨u, path.trans rest, done⟩

/-- The call gives the entry of the callee. -/
theorem Enters.enter (h : Enters base ret sp g m u) (f : GoFrame p H ⟨sp, depth, top⟩ g I start m)
    (text : Linked p I start (base, code)) (deep : d ≤ depth) (fits : slots ≤ top)
    (even : ret &&& ~~~1 = ret) : GoEnter p H d slots base code I start u where
  pc := h.run.pc
  loaded := by
    rw [h.mem]
    exact text.now f
  even := by rwa [h.link]
  frame := by
    rw [h.run.stack, h.run.thread, h.mem]
    exact f.enter deep fits

/-- The caller continues with its own stack pointer at the return address. -/
theorem Enters.back (h : Enters base ret sp g m u) (back : Back u t) : Runs ret sp g t :=
  ⟨back.1.trans h.link, back.2.1.trans h.run.stack, back.2.2.trans h.run.thread⟩

end BtcLean.Impl.ISA.RV64.Method
