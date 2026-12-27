import BtcLean.Impl.ISA.GoShared
import BtcLean.Impl.ISA.RV64.AtomicAdd
import BtcLean.Impl.ISA.RV64.BufferFrame
import BtcLean.Impl.ISA.RV64.GoAsks

/-!
  # Calls of the Go runtime from a routine on RV64

  A routine calls a function of the runtime under its contract, or it adds to
  a shared counter. This module gives the state of the routine after either.

  Checked claims:
  * After the call the routine has its frame and its known words back.
  * An atomic addition to a shared counter keeps the frame and all registers
    apart from the one that receives the old value.
-/

namespace BtcLean.Impl.ISA.RV64.Buffer.Stage

open BtcLean.Impl.Btcd.RiscV (Word Memory State reg)
open BtcLean.Impl.ISA.RV64.Method (Enters Layout Runs)
open BtcLean.Impl.ISA.Segwit (Fields Avoid)

variable {p : Permissions} {lib : Library} {H : GoHeap} {L : Layout} {rs : List (Word × Nat)}
  {sp g ret here : Word} {depth d fee cost slots n : Nat} {I : Word → Prop}
  {start first m : Memory} {l : Fields} {u : State} {f : Word × Array (BitVec 8)}
  {args post : State → Prop} {result : State → State → Prop}

/-- The routine calls a function of the runtime and continues with its
result. -/
theorem ask (b : Stage p H L rs sp g depth I start first l cost m)
    (at_ : Enters f.1 ret sp g m u) (asks : Asks p lib H d fee slots f args result)
    (text : Linked p I start f) (deep : d ≤ depth) (fits : slots ≤ L.top)
    (even : ret &&& ~~~1 = ret) (given : args u) (room : fee ≤ H.room m)
    (next : ∀ v, Runs ret sp g v → result u v → Served p lib post v) : Served p lib post u :=
  (asks I start u (at_.enter b.kept.frame text deep fits even) given (by rwa [at_.mem])).run
    fun v reply => next v (at_.back reply.1) reply.2

/-- A function that writes only the slots of its arguments keeps the known
words of the routine. -/
theorem left (b : Stage p H L rs sp g depth I start first l cost m)
    (at_ : Enters here ret sp g m u) {v : State}
    (e : Spares p H fee (fun sp => [(sp + 8, n)]) u v) (avoid : Avoid l [(8, n)] L.top)
    (fits : 8 + n ≤ L.frame) :
    Stage p H L rs sp g depth I start first l (cost + fee) v.mem := b.called at_ e avoid fits

/-- The routine adds to a shared counter. -/
theorem tally {a : Nat} (b : Stage p H L rs sp g depth I start first l cost u.mem)
    (atomic : Atomic p lib here 31 a n) (text : Linked p I start (here, atomicAdd 31 a n))
    (run : Runs here sp g u)
    (small : a < 32 ∧ n < 32) (some' : a ≠ 0) {c : Word} (at_ : u.regs a = c)
    (lined : c.toNat % 4 = 0) (read : Span p.readable c 4) (write : Span p.writable c 4)
    (shared : Shared p writerAssert H c 4)
    (next : ∀ v, Runs (here + 4) sp g v → (∀ i, i ≠ 31 → v.regs i = u.regs i) →
      Stage p H L rs sp g depth I start first l cost v.mem → Served p lib post v) :
    Served p lib post u := by
  have place : reg u.regs a = c := by simp [reg, some', at_]
  refine (atomic u run.pc ⟨⟨by decide, small⟩, ?_, ?_, ?_, ?_⟩).run fun v reply => ?_
  · rw [run.pc]
    exact text.now b.kept.frame
  · rw [run.pc]
    exact text.1
  · rw [place]
    exact ⟨lined, read⟩
  · rw [place]
    exact ⟨lined, write⟩
  have writes := reply.mem
  rw [place] at writes
  refine next v ⟨by rw [reply.pc, run.pc], (reply.regs 2 (by decide)).trans run.stack,
    (reply.regs 27 (by decide)).trans run.thread⟩ reply.regs ?_
  exact b.step (qs := []) (shared sp _ _ writes) nofun nofun

end BtcLean.Impl.ISA.RV64.Buffer.Stage
