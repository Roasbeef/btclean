import BtcLean.Impl.ISA.X86.Three
import BtcLean.Impl.ISA.X86.BarrierSite

/-!
  # The enabled width-one barrier on x86-64

  Checked claims:
  * From the enabled branch the tokenizer returns true through the
    linked three-word barrier with a possible mapped flush.
  * The buffer retains the new opcode and both overwritten pointers
    after the receiver stores and return.
-/

namespace BtcLean.Impl.ISA.X86.Next

open BtcLean.Impl.Btcd.RiscV (Word Memory DisjointRead readLE store64 readLE_store64)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Barrier (Recorded selected)
open BtcLean.Impl.ISA.RV64 (Span)

set_option maxRecDepth 8192

/-- Preconditions at the stub after a call with this stack, goroutine
and return address. The caller must supply the linked images, buffer
layout and a flush response only for insufficient capacity. -/
def Available (three : Bool) (respond : State → Option State) (protect live : Word → Prop)
    (machine p start limit : Word) (m : Memory) (sp g link fs : Word) : Prop :=
  ∀ s : State, s.pc = Barrier.entry three →
    s.mem = store64 m (sp - 8) link → s.regs 4 = sp - 8 → s.regs 14 = g → s.fsBase = fs →
    Barrier.Site three respond protect live machine p start limit s

variable {respond : State → Option State} {protect live : Word → Prop}
  {machine p start limit : Word}

/-- The three-word call retires its return, the caller records the
three pointers, publishes the opcode and returns true. The protected
caller memory survives up to the receiver stores. -/
theorem logThree (r : Nat → Word) (f : Flags) (m : Memory) (fs : Word) (ra sp bp : Word)
    (mapped : Mapped btcdAMD64NextBase btcdAMD64Next m)
    (code : Span protect btcdAMD64NextBase btcdAMD64Next.size)
    (obj : Span protect (r 0) 88)
    (text : DisjointRead (r 0) 88 btcdAMD64NextBase btcdAMD64Next.size)
    (stack : r 4 = frame sp)
    (link : Span protect sp 8) (back : Span protect (sp - 8) 8)
    (slot : DisjointRead (r 0) 88 (sp - 8) 8) (ret : DisjointRead (r 0) 88 sp 8)
    (saved : readLE m (sp - 8) 8 = bp) (caller : readLE m sp 8 = ra)
    (low : r 46 = 0) (high : r 47 = 0)
    (ready : Available true respond protect live machine p start limit m (r 4) (r 14)
      (btcdAMD64NextBase + 133) fs) :
    Run (Barrier.FlushCall respond) ⟨btcdAMD64NextBase + 120, r, f, m, fs⟩ (fun t =>
      t.pc = ra ∧ t.regs 4 = sp + 8 ∧ t.regs 5 = bp ∧ t.regs 14 = r 14 ∧
      t.fsBase = fs ∧ t.regs 46 = 0 ∧ t.regs 47 = 0 ∧ t.regs 0 = 1 ∧
      Recorded t.mem p (selected true p start limit)
        [r 7, readLE m (r 0 + 40) 8, readLE m (r 0 + 48) 8] ∧
      ∃ heap, Keeps protect m heap ∧
        t.mem = BtcLean.Impl.Btcd.RiscV.Tokenizer.publishOne heap (r 0) (r 7)) := by
  obtain ⟨s, path, pc, mem, seg, rsp, thread, tok, op, old, data, lo, hi⟩ :=
    callThree r f m fs mapped
  have site := ready s pc mem rsp thread seg
  have run := site.run pc (lo.trans low) (hi.trans high)
  have push : Keeps protect m s.mem := by
    apply site.link.keeps
    rw [mem, rsp]
    exact fun _ _ apart => apart.read_store _ _
  apply WithCalls.prepend (Through.native path)
  apply WithCalls.bind run
  rintro ⟨base, u, flags, heap, fs2⟩
    ⟨⟨backPC, fsEq, restored, ptr, zeroL, zeroH, regs, cursor, _⟩, same, _⟩
  dsimp only at backPC ptr regs cursor same fsEq restored zeroL zeroH
  change base = readLE s.mem (s.regs 4) 8 at backPC
  change u 4 = s.regs 4 + 8 at restored
  have next : base = btcdAMD64NextBase + 133 := by
    rw [backPC, rsp, mem, readLE_store64]
  have keep : Keeps protect m heap := fun a h => (same a h).trans (push a h)
  have stack' : u 4 = frame sp := by
    rw [restored, rsp, BitVec.sub_add_cancel, stack]
  have seg' := fsEq.trans seg
  clear fsEq
  subst fs2
  clear backPC
  subst base
  have receiver : u 0 = r 0 := (regs 0 (by decide) (by decide) (by decide)).trans tok
  have goroutine : u 14 = r 14 := (regs 14 (by decide) (by decide) (by decide)).trans thread
  have record : u 7 = r 7 := (regs 7 (by decide) (by decide) (by decide)).trans op
  have previous : u 1 = readLE m (r 0 + 40) 8 :=
    (regs 1 (by decide) (by decide) (by decide)).trans old
  have payload : u 2 = readLE m (r 0 + 48) 8 :=
    (regs 2 (by decide) (by decide) (by decide)).trans data
  have fill := fillThree u flags heap fs (keep.mapped code mapped)
    (by rw [ptr]; exact site.area.slots.apart code)
  apply WithCalls.prepend (Through.native fill)
  rw [ptr]
  let xs := [u 7, u 1, u 2]
  obtain ⟨preserved, logged⟩ := site.area.fill (xs := xs) keep cursor
  have done := finishOne u flags _ fs ra sp bp (preserved.mapped code mapped)
    (receiver.symm ▸ text) (receiver.symm ▸ slot) (receiver.symm ▸ ret)
    ((preserved.read back).trans saved) ((preserved.read link).trans caller) stack' zeroL zeroH
  apply WithCalls.map (run_of_finishes done)
  rintro t ⟨exit, endSP, endBP, g, tls, l, h, ok, out⟩
  rw [receiver] at out
  refine ⟨exit, endSP, endBP, g.trans goroutine, tls, l.trans zeroL, h.trans zeroH, ok,
    ?_, _, preserved, ?_⟩
  · rw [out]
    rw [← record, ← previous, ← payload]
    exact logged.framed site.area obj (fun _ _ apart => published_read apart _ _)
  · rw [← record]
    exact out

end BtcLean.Impl.ISA.X86.Next
