import BtcLean.Impl.ISA.RV64.SeparatorAppend

/-!
  # The whole loop of RV64 removeOpcodeRaw

  Checked claims:
  * From any loop state, every run returns to the caller.
  * The returned slice holds the script without its separators. It is the
    script slice itself exactly if there was none.
  * Every protected byte outside the stack area keeps its value.
-/

namespace BtcLean.Impl.ISA.RV64.Separators

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.Spend (scriptChunk)
open BtcLean.Script.Sighash (removeCodeSeparators)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {c : Call}
  {code out : List UInt8} {m : Memory} {pos : Nat} {changed : Bool} {buf : Word} {s : State}

/-- The caller's view after the return. A result as long as the script is the
script slice itself, and a shorter one is a fresh buffer. -/
structure Answer (p : Permissions) (H : GoHeap) (c : Call) (code result : List UInt8)
    (m : Memory) (t : State) : Prop where
  /-- Execution is at the return link. -/
  pc : t.pc = c.back
  /-- The caller's stack pointer is restored. -/
  stack : t.regs 2 = c.sp + 192
  /-- The goroutine register is unchanged. -/
  thread : t.regs 27 = c.thread
  /-- The result is not longer than the script. -/
  short : result.length ≤ code.length
  /-- The result length. -/
  len : t.regs 11 = word result.length
  /-- The result bytes. -/
  bytes : Stored (t.regs 10) result t.mem
  /-- An unchanged script is returned in place, with its capacity. -/
  same : result.length = code.length → t.regs 10 = c.src ∧ t.regs 12 = word c.cap
  /-- A shorter result lies in a new buffer as large as the script. -/
  fresh : result.length < code.length → t.regs 12 = word code.length ∧
    Span p.readable (t.regs 10) code.length ∧ Span p.writable (t.regs 10) code.length ∧
    ∀ i, i < code.length → ¬H.live m (t.regs 10 + BitVec.ofNat 64 i) ∧
      H.live t.mem (t.regs 10 + BitVec.ofNat 64 i)
  /-- At most this buffer was taken from the heap. -/
  grown : H.Grown (H.charge code.length) m t.mem
  /-- Safe bytes that belong to the caller are unchanged. -/
  kept : ∀ x, H.Safe c.sp m x → c.Spared x → t.mem x = m x

/-- The exhausted loop returns the result of the Script rule. -/
theorem Replied.returned (reply : Replied p H c code m code.length out changed buf 0 s)
    (frame : Frame p c code.length) (plan : Spend.Stripping code code.length out changed) :
    CheckedArrives p s (Answer p H c code (removeCodeSeparators code) m) := by
  have held := reply.held
  have whole := plan.last
  cases changed with
  | true =>
    have back := exhausted (r := s.regs) (changed := true) held.main frame.text
      (Frame.whole frame.read) frame.aligned reply.stack reply.result reply.saved.buf
      reply.output.mode held.link frame.even rfl (reply.saved.len rfl) (reply.saved.room rfl)
    rw [← reply.pc] at back
    obtain ⟨_, t, path, _, step, pc, mem, sp, g, ptr, len, cap⟩ := back
    simp only [↓reduceIte] at ptr
    refine ⟨t, path.tail step, ?_⟩
    have shorter := plan.shorter
    exact {
      pc := pc
      stack := sp
      thread := g.trans reply.thread
      short := shorter.le
      len := by rw [← whole]; exact len
      bytes := by rw [← whole, mem, ptr]; exact reply.output.stored rfl
      same := fun eq => absurd eq shorter.ne
      fresh := fun _ => by
        rw [ptr]
        exact ⟨cap, reply.output.read rfl, reply.output.write rfl, fun i hi =>
          ⟨reply.output.fresh rfl i hi, by rw [mem]; exact reply.output.live rfl i hi⟩⟩
      grown := by rw [mem]; exact reply.output.grown
      kept := fun x k off => by rw [mem]; exact reply.kept x k off }
  | false =>
    have back := exhausted (r := s.regs) (changed := false) held.main frame.text
      (Frame.whole frame.read) frame.aligned reply.stack reply.result reply.saved.buf
      reply.output.mode held.link frame.even rfl held.sizeSlot held.capSlot
    rw [← reply.pc] at back
    obtain ⟨_, t, path, _, step, pc, mem, sp, g, ptr, len, cap⟩ := back
    simp only [Bool.false_eq_true, ↓reduceIte] at ptr
    rw [held.srcSlot] at ptr
    refine ⟨t, path.tail step, ?_⟩
    rw [plan.kept]
    exact {
      pc := pc
      stack := sp
      thread := g.trans reply.thread
      short := le_rfl
      len := len
      bytes := by rw [mem, ptr]; exact held.script
      same := fun _ => ⟨ptr, cap⟩
      fresh := fun lt => absurd lt (lt_irrefl _)
      grown := by
        rw [mem]
        exact ⟨reply.output.grown.live, reply.output.grown.room.trans (by simp)⟩
      kept := fun x k off => by rw [mem]; exact reply.kept x k off }

/-- From any loop state, every run returns the script without its separators. -/
theorem Head.returned (head : Head p H c code m pos out changed buf s)
    (moves : Moves p lib)
    (alloc : Allocates p lib H)
    (frame : Frame p c code.length) (owned : Owned H m c code.length) :
    Served p lib (Answer p H c code (removeCodeSeparators code) m) s := by
  induction left : code.length - pos using Nat.strong_induction_on generalizing pos out changed
    buf s with
  | _ left ih =>
  have plan := head.plan
  have room := plan.room.trans plan.inside
  refine Served.block (head.call frame owned) fun t call => ?_
  rcases plan.inside.eq_or_lt with rfl | lt
  · refine Served.block (call.stop frame owned room) fun u reply => ?_
    exact Served.block (reply.returned frame plan) fun v done => .done done
  obtain ⟨tok, rest, parsed, _⟩ := plan.parses.read lt
  have order : pos < pos + tok.byteSize := by
    have width := Spend.tokenCursor lt parsed
    omega
  refine Served.block (call.read frame owned room lt parsed) fun u ⟨reply, input, opcode⟩ => ?_
  refine Served.block (reply.arm frame input opcode) fun v ⟨arm, pc⟩ => ?_
  have again {out' changed' buf' w} (next : Head p H c code m (pos + tok.byteSize) out'
      changed' buf' w) : Served p lib (Answer p H c code (removeCodeSeparators code) m) w :=
    ih _ (by omega) next rfl
  by_cases sep : tok.opcode = 171
  · rw [ite_eq_left sep] at pc
    have next := plan.skip lt parsed sep
    cases changed with
    | true => exact Served.block (arm.drop frame pc next) fun w step => again step
    | false =>
      exact (arm.reserve moves alloc frame owned pc order (plan.same rfl) next).bind
        fun w ⟨_, step⟩ => again step
  rw [ite_eq_right sep] at pc
  have next := plan.keep lt parsed sep
  cases changed with
  | true =>
    exact (arm.append moves frame owned pc order plan.room next).bind fun w step => again step
  | false => exact Served.block (arm.idle frame pc next) fun w step => again step

end BtcLean.Impl.ISA.RV64.Separators
