import BtcLean.Impl.ISA.FrameQuad
import BtcLean.Impl.ISA.GoShared
import BtcLean.Impl.ISA.X86.AtomicAdd
import BtcLean.Impl.ISA.X86.GoAsks
import BtcLean.Impl.ISA.X86.GoKept

/-!
  # Calls of the Go runtime from a routine on x86-64

  A routine calls a function of the runtime under its contract, or it adds to
  a shared counter. This module gives the state of the routine after either.

  Checked claims:
  * A call under a contract continues at the return address with the result
    of the contract.
  * A function that writes only the slots of its arguments keeps the known
    words of the routine.
  * An atomic addition to a shared counter keeps the frame and all registers
    apart from EDX.
  * A part of linked code is linked code.
  * The current words at a place in the frame are known words.
  * A write to memory that no routine relies on keeps the known words.
  * A function that also writes 96 bytes of its stack keeps the known words
    elsewhere.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {lib : Library} {H : GoHeap} {L : Layout} {sp g ret here c : Word}
  {depth d fee cost slots n : Nat} {I : Word → Prop} {start first m : Memory} {l : Fields}
  {u v : State} {f : Word × Array (BitVec 8)} {args post : State → Prop}
  {result : State → State → Prop}

/-- A part of linked code is linked code. -/
theorem Linked.part {base : Word} {code sub : Array (BitVec 8)} (h : Linked p I start (base, code))
    (off : Nat) (fits : off + sub.size ≤ code.size)
    (same : ∀ i, i < sub.size → code[off + i]! = sub[i]!) :
    Linked p I start (base + word off, sub) := by
  obtain ⟨ex, span, image⟩ := h
  refine ⟨UserSpan.field ex off _ fits, span.field off _ fits, fun i hi => ?_⟩
  rw [word, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact (image (off + i) (by dsimp only at hi ⊢; omega)).trans (same i hi)

/-- The current words at a place in the frame are known words. -/
theorem Kept.known
    (h : Kept p H L sp g depth I start first l cost m) (o : Nat) (inner : o + 32 ≤ L.top) :
    Kept p H L sp g depth I start first (Taproot.quad o (Taproot.words m (sp + word o)) ++ l) cost
      m := by
  have at_ (i : Nat) : readLE m (sp + word (o + 8 * i)) 8 = Taproot.words m (sp + word o) i := by
    rw [Taproot.words, BitVec.add_assoc]
    exact congrArg (fun x => readLE m (sp + x) 8) (BitVec.ofNat_add _ _)
  have cases_ {q : Nat × Nat × Word}
      (mem : q ∈ Taproot.quad o (Taproot.words m (sp + word o)) ++ l) :
      q ∈ l ∨ ∃ i, i < 4 ∧ q = (o + 8 * i, 8, Taproot.words m (sp + word o) i) := by
    rcases List.mem_append.mp mem with mem | mem
    · simp only [Taproot.quad, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl | rfl
      exacts [.inr ⟨0, by decide, rfl⟩, .inr ⟨1, by decide, rfl⟩, .inr ⟨2, by decide, rfl⟩,
        .inr ⟨3, by decide, rfl⟩]
    exact .inl mem
  refine { h with holds := fun q mem => ?_, inside := fun q mem => ?_ }
  · rcases cases_ mem with mem | ⟨i, _, rfl⟩
    exacts [h.holds q mem, at_ i]
  · rcases cases_ mem with mem | ⟨i, small, rfl⟩
    · exact h.inside q mem
    dsimp only
    omega

/-- The routine calls a function of the runtime and continues with its
result. -/
theorem Kept.ask (h : Kept p H L sp g depth I start first l cost m)
    (at_ : Enters f.1 ret sp g m u) (asks : Asks p lib H d fee slots f args result)
    (text : Linked p I start f) (deep : 8 + d ≤ depth) (fits : slots ≤ 8 + L.top)
    (canonical : ret.toNat < 2 ^ 47) (given : args u) (room : fee ≤ H.room u.mem)
    (next : ∀ v, Runs ret sp g v → result u v → Served p lib post v) : Served p lib post u :=
  (asks I start u (at_.enter h.frame text deep fits canonical) given room).run
    fun v reply => next v (at_.back reply.1) reply.2

/-- A function that writes only the slots of its arguments keeps the known
words of the routine. -/
theorem Kept.left (h : Kept p H L sp g depth I start first l cost m)
    (at_ : Enters here ret sp g m u) (deep : 8 ≤ depth)
    (e : Spares p H fee (fun sp => [(sp + 8, n)]) u v) (avoid : Avoid l [(0, n)] L.top)
    (fits : n ≤ L.frame) : Kept p H L sp g depth I start first l (cost + fee) v.mem :=
  h.called at_ deep e avoid fits

/-- The second argument slot of a callee lies at the offset 112 of the frame of
its caller. -/
theorem slot_120 (sp : Word) : sp - 8 + 120 = sp + word 112 := by
  rw [word]
  bv_decide

/-- A function that writes the slots of its arguments and the 96 bytes at the
offset 120 of its stack keeps the known words of the routine elsewhere. -/
theorem Kept.visit (h : Kept p H L sp g depth I start first l cost m)
    (at_ : Enters here ret sp g m u) (deep : 8 ≤ depth)
    (e : GoEffect p writerAssert H (u.regs 4) [(u.regs 4 + 120, 96), (u.regs 4 + 8, 24)] fee
      u.mem v.mem)
    (avoid : Avoid l [(112, 96), (0, 24)] L.top) (fits : 208 ≤ L.frame) :
    Kept p H L sp g depth I start first l (cost + fee) v.mem := by
  have e := at_.effect (qs := [(sp + word 112, 96), (sp + word 0, 24)]) h.frame deep e
    fun r mem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl
      · exact .inr ⟨_, .head _, by rw [at_.1.stack, slot_120]; exact .refl _⟩
      · exact .inr ⟨_, .tail _ (.head _), by
          rw [at_.1.stack, BitVec.sub_add_cancel, show sp + word 0 = sp from BitVec.add_zero _]
          exact .refl _⟩
  refine h.step (rs := [(112, 96), (0, 24)]) e avoid fun r mem => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl <;> exact .inl (by dsimp only; omega)

/-- A write to memory that no routine relies on keeps the known words of the
routine. -/
theorem Kept.share {heap : Memory} (h : Kept p H L sp g depth I start first l cost m)
    (shared : Shared p writerAssert H c n) (writes : Changes [(c, n)] m heap) :
    Kept p H L sp g depth I start first l cost heap := by
  simpa using h.step (rs := []) (shared sp _ _ writes) (fun q mem => ⟨h.inside q mem, nofun⟩) nofun

/-- The routine adds to the shared counter at the offset 16 of the object in
RAX. -/
theorem Kept.tally (h : Kept p H L sp g depth I start first l cost u.mem) (user : Canonical p)
    (atomic : Atomic p lib here) (text : Linked p I start (here, counterAdd))
    (run : Runs here sp g u) (at_ : u.regs 0 + 16 = c) (read : Span p.readable c 4)
    (write : Span p.writable c 4) (shared : Shared p writerAssert H c 4)
    (next : ∀ v, Runs (here + 5) sp g v → (∀ i, i ≠ 2 → v.regs i = u.regs i) →
      v.fsBase = u.fsBase → Kept p H L sp g depth I start first l cost v.mem →
      Served p lib post v) :
    Served p lib post u := by
  refine (atomic u run.pc ⟨?_, ?_, ?_, ?_⟩).run fun v reply => ?_
  · rw [run.pc]
    exact text.now h.frame
  · rw [run.pc]
    exact text.1
  · rw [at_]
    exact user.read read
  · rw [at_]
    exact user.write write
  have writes := reply.mem
  rw [at_] at writes
  refine next v ⟨by rw [reply.pc, run.pc], (reply.regs 4 (by decide)).trans run.stack,
    (reply.regs 14 (by decide)).trans run.thread, (reply.regs 46 (by decide)).trans run.low,
    (reply.regs 47 (by decide)).trans run.high⟩ reply.regs reply.fs ?_
  simpa using h.step (rs := []) (shared sp _ _ writes) (fun q mem => ⟨h.inside q mem, nofun⟩) nofun

end BtcLean.Impl.ISA.X86
