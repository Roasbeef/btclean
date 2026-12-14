import BtcLean.Impl.ISA.X86.EvalInsertMove

/-!
  # Reaching the empty tail shift for an inline insertion

  The position is the old end and the vector has spare capacity.
  The machine still calls memmove. Its source and destination are
  distinct and the byte count is zero.

  Checked claims:
  * The prologue preserves the count and guard reads.
  * The direct, non-growing path reaches the linked stub with the
    original insertion address and no bytes to shift.
-/

namespace BtcLean.Impl.ISA.X86.Eval.InlineInsert

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m heap : Memory} {f : Flags} {r : Nat → Word}
  {base sp fs data atByte script guard : Word} {s t : State} {n : Nat}

open Scan (Framed)

/-- The insert helper saves five registers, the canary and the link
for the call to memmove. -/
def shifted (m : Memory) (sp : Word) (r : Nat → Word) (fs : Word) : Memory :=
  let slots := storeLE 8 (prologue m sp r) (sp + 8) (readLE m (fs + 40) 8)
  storeLE 8 slots (sp - 8) (coreAMD64PrevectorInsertBase + 73)

private theorem saved (m : Memory) (sp : Word) (r : Nat → Word) :
    Framed m (prologue m sp r) sp 56 := by
  unfold prologue
  iterate 5 apply Framed.write (by decide)
  exact fun _ _ _ => rfl

/-- The reached transfer keeps the original script and byte reference
in callee-saved registers and passes a zero-length move at the end. -/
structure AtShift (sp : Word) (n : Nat) (s t : State) : Prop where
  /-- The target is the linked import stub. -/
  pc : t.pc = coreAMD64MemmovePLTBase
  /-- The thread pointer is unchanged. -/
  tls : t.fsBase = s.fsBase
  /-- All writes are the saved frame and the transfer link. -/
  mem : t.mem = shifted s.mem sp s.regs s.fsBase
  /-- The stack points at the transfer link. -/
  rsp : t.regs 4 = sp - 8
  /-- RBP holds the output script. -/
  script : t.regs 5 = s.regs 7
  /-- R13 holds the old end. -/
  pos : t.regs 13 = s.regs 7 + word n
  /-- R14 keeps the byte reference. -/
  ref : t.regs 14 = s.regs 2
  /-- R15 is unchanged. -/
  keep : t.regs 15 = s.regs 15
  /-- Destination follows source by one byte and the count is zero. -/
  args : t.regs 7 = s.regs 7 + word n + 1 ∧ t.regs 6 = s.regs 7 + word n ∧ t.regs 2 = 0

/-- A direct insertion at the end with space for one byte reaches
the actual memmove stub without calling the capacity helper. -/
theorem request (code : Mapped coreAMD64PrevectorInsertBase coreAMD64PrevectorInsert s.mem)
    (ex : UserSpan p.executable coreAMD64PrevectorInsertBase coreAMD64PrevectorInsert.size)
    (pc : s.pc = coreAMD64PrevectorInsertBase)
    (rsp : s.regs 4 = sp + 56) (write : UserSpan p.writable sp 56)
    (link : UserSpan p.writable (sp - 8) 8)
    (pos : s.regs 6 = s.regs 7 + word n) (small : n < 28)
    (size : readLE s.mem (s.regs 7 + 28) 4 = word n)
    (access : UserSpan p.readable (s.regs 7 + 28) 4)
    (tls : UserSpan p.readable (s.fsBase + 40) 8)
    (count : DisjointRead sp 56 (s.regs 7 + 28) 4)
    (canary : DisjointRead sp 56 (s.fsBase + 40) 8) :
    ∃ t, CheckedTrace p s t ∧ AtShift sp n s t := by
  obtain ⟨_, u, begin, next, seg, heap, top, ref, bp, bx, dst, last⟩ :=
    save (fs := s.fsBase) (f := s.flags) code ex rsp write
  rw [addZero, ← pc] at begin
  have trace : CheckedTrace p s u := begin
  have frame : Framed s.mem u.mem sp 56 := by rw [heap]; apply saved
  obtain ⟨_, v, measure, movePC, seg', mem, atSP, off, len, dest, _, index, arg, tail⟩ :=
    room (fs := u.fsBase) (f := u.flags) (preserve trace code ex) ex top write
      dst (bx.trans pos) small ((frame _ _ count).trans size) access (by rw [seg]; exact tls)
  rw [← next] at measure
  have path := trace.trans measure
  obtain ⟨_, t, call, target, fs, changes, sp', obj, point, byte, kept, args⟩ :=
    moveCall (fs := v.fsBase) (f := v.flags) (preserve path code ex) ex atSP link
      (dest.trans bp) off index len
  rw [← movePC] at call
  refine ⟨t, path.trans call, target, fs.trans (seg'.trans seg), ?_, sp', obj, point,
    byte.trans (arg.trans ref), kept.trans (tail.trans last), args⟩
  rw [changes, mem, seg, frame _ _ canary, heap]
  rfl

end BtcLean.Impl.ISA.X86.Eval.InlineInsert
