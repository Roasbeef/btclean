import BtcLean.Impl.ISA.RV64.Three
import BtcLean.Impl.ISA.RV64.BarrierSite

/-!
  # The enabled width-one barrier on RV64

  Checked claims:
  * From the enabled branch the tokenizer returns true through the
    linked three-word barrier with a possible mapped flush.
  * The buffer retains the new opcode and both overwritten pointers
    after the receiver stores and return.
-/

namespace BtcLean.Impl.ISA.RV64.Next

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Barrier (Recorded selected)
open BtcLean.Impl.ISA.RV64 (Span)

set_option maxRecDepth 8192

/-- Preconditions at the stub after a call with this stack, goroutine
and return address. The caller must supply the linked images, buffer
layout and a flush response only for insufficient capacity. -/
def Available (three : Bool) (respond : State → Option State) (protect live : Word → Prop)
    (machine p start limit : Word) (m : Memory) (sp g link : Word) : Prop :=
  ∀ s : State, s.pc = Barrier.entry three →
    s.mem = m → s.regs 2 = sp → s.regs 27 = g → s.regs 1 = link →
    Barrier.Site three respond protect live machine p start limit s

variable {respond : State → Option State} {protect live : Word → Prop}
  {machine p start limit : Word}

/-- The three-word call retires its return, the caller records the
three pointers, publishes the opcode and returns true. The protected
caller memory survives up to the receiver stores. -/
theorem logThree (r : Nat → Word) (m : Memory) (ra sp : Word)
    (mapped : Mapped btcdRV64NextBase btcdRV64Next m)
    (code : Span protect btcdRV64NextBase btcdRV64Next.size)
    (obj : Span protect (r 10) 88)
    (text : DisjointRead (r 10) 88 btcdRV64NextBase btcdRV64Next.size)
    (stack : r 2 = frame sp)
    (back : Span protect (frame sp) 8) (slot : DisjointRead (r 10) 88 (frame sp) 8)
    (saved : readLE m (frame sp) 8 = ra) (aligned : ra &&& ~~~1 = ra)
    (tramp : Mapped btcdRV64GCWriteBarrier3TrampolineBase
      btcdRV64GCWriteBarrier3Trampoline m)
    (ready : Available true respond protect live machine p start limit m (r 2) (r 27)
      (btcdRV64NextBase + 158)) :
    Run (Barrier.FlushCall respond) ⟨btcdRV64NextBase + 146, r, m⟩ (fun t =>
      t.pc = ra ∧ t.regs 1 = ra ∧ t.regs 2 = sp ∧ t.regs 27 = r 27 ∧ t.regs 10 = 1 ∧
      Recorded t.mem p (selected true p start limit)
        [r 5, readLE m (r 10 + 40) 8, readLE m (r 10 + 48) 8] ∧
      ∃ heap, Keeps protect m heap ∧
        t.mem = BtcLean.Impl.Btcd.RiscV.Tokenizer.publishOne heap (r 10) (r 5)) := by
  obtain ⟨s, path, pc, mem, link, rsp, thread, tok, op, old, data⟩ :=
    callThree r m mapped tramp
  have site := ready s pc mem rsp thread link
  have alignedLink : s.regs 1 &&& ~~~1 = s.regs 1 := by
    rw [link]
    decide
  have run := site.run pc alignedLink
  apply WithCalls.prepend (Through.native path)
  apply WithCalls.bind run
  rintro ⟨base, u, heap⟩ ⟨⟨backPC, ptr, regs, cursor, _⟩, same, _⟩
  dsimp only at backPC ptr regs cursor same
  have next : base = btcdRV64NextBase + 158 := backPC.trans link
  have keep : Keeps protect m heap := mem ▸ same
  have stack' : u 2 = frame sp := (regs 2 (by decide) (by decide) (by decide)).trans
    (rsp.trans stack)
  clear backPC
  subst base
  have receiver : u 10 = r 10 := (regs 10 (by decide) (by decide) (by decide)).trans tok
  have goroutine : u 27 = r 27 := (regs 27 (by decide) (by decide) (by decide)).trans thread
  have record : u 5 = r 5 := (regs 5 (by decide) (by decide) (by decide)).trans op
  have previous : u 6 = readLE m (r 10 + 40) 8 :=
    (regs 6 (by decide) (by decide) (by decide)).trans old
  have payload : u 7 = readLE m (r 10 + 48) 8 :=
    (regs 7 (by decide) (by decide) (by decide)).trans data
  have fill := fillThree u heap (keep.mapped code mapped)
    (by rw [ptr]; exact site.area.slots.apart code)
  apply WithCalls.prepend (Through.native fill)
  rw [ptr]
  let xs := [u 5, u 6, u 7]
  obtain ⟨preserved, logged⟩ := site.area.fill (xs := xs) keep cursor
  have done := finishOne u _ ra sp (preserved.mapped code mapped)
    (receiver.symm ▸ text) (receiver.symm ▸ slot) ((preserved.read back).trans saved) stack' aligned
  apply WithCalls.map (run_of_finishes done)
  rintro t ⟨exit, raEq, endSP, g, ok, out⟩
  rw [receiver] at out
  refine ⟨exit, raEq, endSP, g.trans goroutine, ok, ?_, _, preserved, ?_⟩
  · rw [out]
    rw [← record, ← previous, ← payload]
    exact logged.framed site.area obj (fun _ _ apart => published_read apart _ _)
  · rw [← record]
    exact out

end BtcLean.Impl.ISA.RV64.Next
