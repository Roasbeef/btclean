import BtcLean.Impl.ISA.RV64.WitnessInstall
import BtcLean.Impl.ISA.Core.Heap

/-!
  # The Core RV64 witness return after allocation

  A successful opcode and size match requires a copy of the program.
  The original verifier supplies an empty destination vector. Code,
  frame, guard and source remain live during allocation.

  Checked claims:
  * The checked helper returns one and restores its saved registers.
  * The caller receives the complete program in a fresh allocation.
  * All live reads outside the three vector pointers retain their
    values from the allocator return.
-/

namespace BtcLean.Impl.ISA.RV64.Verify.Witness

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {base sp guard data stop : Word} {r regs : Nat → Word} {m heap : Memory}
  {p : Permissions} {bytes : List UInt8}

variable {src dst : Word} {live : Word → Prop}

/-- The caller keeps the vector, stack, executable image and guard live
and supplies a separate writable vector header for the result. -/
structure Destination (p : Permissions) (live : Word → Prop) (base sp guard vec : Word) : Prop where
  /-- The helper can execute all remaining instructions. -/
  text : TextAccess p base coreRV64IsWitnessProgram.size ∧
    Span live base coreRV64IsWitnessProgram.size ∧
    DisjointRead vec 24 base coreRV64IsWitnessProgram.size
  /-- The frame is aligned and protected from both writes. -/
  frame : Span p.readable sp 96 ∧ Span live sp 96 ∧ sp.toNat % 16 = 0 ∧
    DisjointRead vec 24 sp 96
  /-- The guard remains readable and disjoint from the vector. -/
  key : DataAccess p.readable guard 8 ∧ Span live guard 8 ∧ DisjointRead vec 24 guard 8
  /-- The three vector fields are live and accessible. -/
  output : Span p.readable vec 24 ∧ Span p.writable vec 24 ∧ (vec.toNat % 8 = 0) ∧
    Span live vec 24

/-- The caller receives the exact program, the successful Boolean
and its original saved registers. The vector header is the only
live region that changes after the allocator returns. -/
def Copied (r : Nat → Word) (m : Memory) (live : Word → Prop)
    (dst : Word) (bytes : List UInt8) (t : State) : Prop :=
  t.pc = r 1 ∧ GetOp.Restored r t.regs ∧ t.regs 10 = 1 ∧
    Output.Holds t.mem (r 12) dst (dst + word bytes.length) bytes ∧
    Heap.Preserved live (r 12) 24 m t.mem

/-- The allocator continuation copies a nonempty program into the
fresh allocation, publishes its header and returns true to the caller. -/
theorem afterNew (mapped : Text.Mapped base coreRV64IsWitnessProgram m)
    (env : Destination p live base sp guard (r 12))
    (stack : r 2 = sp + 96) (link : r 1 &&& ~~~1 = r 1)
    (saved : Spills r m sp (readLE m guard 8))
    (pending : Pending r regs sp guard src bytes.length)
    (view : ScriptRange m src stop bytes) (pos : 0 < bytes.length)
    (read : Span p.readable src bytes.length) (held : Span live src bytes.length)
    (ptr : regs 10 = dst) (fresh : Heap.Fresh live p.readable p.writable 0 0 dst bytes.length)
    (empty : readLE m (r 12) 8 = 0) :
    Returns p ⟨base + 248, regs, m⟩ (Copied r m live dst bytes) := by
  obtain ⟨⟨ex, text, codeGap⟩, ⟨frame, localLive, aligned, localGap⟩,
    ⟨valid, key, keyGap⟩, get, put, align, vec⟩ := env
  have safe := fresh.apart text
  obtain ⟨⟨pc, rs, heap⟩, path, dest, copied, ready⟩ :=
    copy mapped safe (fresh.apart held) view.bound pos ex read fresh.2.1 pending ptr
  dsimp only at dest copied ready
  subst pc
  have code := copied.1.mapped safe mapped
  have null : readLE heap (r 12) 8 = 0 :=
    (copied.1 _ _ (fresh.apart (by simpa using vec.field 0 8 (by decide)))).trans empty
  obtain ⟨⟨addr, next, mem⟩, flush, back, same, kept, yes⟩ :=
    install code ex codeGap get put align null ready
  dsimp only at back same kept yes
  subst addr mem
  have writes := Output.install_frame heap (r 12) dst bytes.length
  have preserve : Heap.Preserved live (r 12) 24 m (Output.install heap (r 12) dst bytes.length) :=
    fun a n h apart => (writes _ _ apart).trans (copied.1 _ _ (fresh.apart h))
  have spills : Spills r (Output.install heap (r 12) dst bytes.length) sp
      (readLE (Output.install heap (r 12) dst bytes.length) guard 8) := by
    rw [preserve _ _ key keyGap]
    exact saved.after fun i _ fit =>
      preserve _ _ (localLive.field i 8 fit) (localGap.field i 8 fit)
  have now := writes.mapped codeGap code
  obtain ⟨before, out, rest, ret, step, pc, restored, value, unchanged⟩ :=
    restore now ex frame (by omega) stack link valid spills kept
  refine ⟨before, out, path.trans (flush.trans rest), ret, step, pc, restored, value.trans yes, ?_⟩
  rw [unchanged]
  refine ⟨Output.install_holds (fresh.1.apart vec) ?_, preserve⟩
  intro i hi
  exact (copied.2 i hi).trans (view.contents i hi)

end BtcLean.Impl.ISA.RV64.Verify.Witness
