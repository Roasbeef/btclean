import BtcLean.Impl.ISA.X86.EvalCopyReturn
import BtcLean.Impl.ISA.X86.GetOpCheckedResult

/-!
  # The first reader allocation in x86-64 EvalScript

  GetScriptOp calls operator new with RSP at the interpreter's
  RSP minus 104. The allocator can spill RBX and push its own
  return word below this address. The later stack copy will use
  those sixteen bytes again.

  Checked claims:
  * The reader gets its allocation contract without requiring that
    the two temporary words retain their old contents.
  * The actual allocation still avoids the entire live region,
    including those future stack slots.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Payload

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Scan (Framed)
open GetOp (newPC deletePC UserPermit)
open Numeric (LiveExit)

set_option maxRecDepth 65536

variable {live : Word → Prop} {p : Permissions} {m heap out : Memory} {f : Flags}
  {r regs : Nat → Word} {base sp low fs err ret data stop canary buf a : Word}
  {op : UInt8} {tail rest : List UInt8} {token : Script.Token} {n k : Nat}
  {s t u : State} {response : State → Option State}

/-- The allocator can use the lowest sixteen bytes of the later
copy helper's frame while the reader is active. -/
def readerLive (live : Word → Prop) (low x : Word) : Prop :=
  live x ∧ 16 ≤ (x - (low + 16)).toNat

/-- A live span outside those two words still has to be preserved. -/
theorem readerSpan (span : Span live a n) (safe : DisjointRead (low + 16) 16 a n) :
    Span (readerLive live low) a n :=
  ⟨span.1, fun i hi => ⟨span.2 i hi, safe i hi⟩⟩

/-- A reader allocation follows the actual operator new call with
the payload size in RDI and the link to the reader at offset 409. -/
def Allocated (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (base sp low ptr : Word) (n : Nat) (s t : State) : Prop :=
  Numeric.ViaNew p (readerLive live low) response (newPC (base + 0xd3b0))
    (base + 0xd3b0 + 409) (sp - 96 - 8) (word n) ptr s t

/-- At the reached reader request, operator new returns a separate
buffer of the requested size. It may overwrite its own stack words. -/
def Runtime (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (base sp low : Word) (start : State) : Prop :=
  ∀ s, Reaches start s → s.pc = newPC (base + 0xd3b0) →
    Mapped s.pc coreAMD64OperatorNew s.mem → s.regs 4 = sp - 96 - 8 →
    readLE s.mem (sp - 96 - 8) 8 = base + 0xd3b0 + 409 →
    ∀ n, 0 < n → n < 2 ^ 31 → s.regs 7 = word n →
      ∃ t, response s = some t ∧ GetOp.Resumes (readerLive live low) s t ∧
        Heap.Fresh live (UserPermit p.readable) (UserPermit p.writable) 0 0 (t.regs 0) n

/-- The reader starts with a null vector, so no sized delete follows
the allocation and the response only has to preserve readerLive. -/
theorem Runtime.reader (runtime : Runtime p live response base sp low s)
    (path : CheckedTrace p s t) :
    GetOp.Allocator response (readerLive live low) (UserPermit p.readable) (UserPermit p.writable)
      (base + 0xd3b0) (sp - 96) 0 0 t := by
  intro call reached pc image top link n pos bound size
  rw [top] at link
  obtain ⟨back, reply, kept, fresh⟩ :=
    runtime call (path.reaches.trans reached) pc (by rw [pc]; exact image) top link n pos bound size
  refine ⟨back, reply, kept, ⟨⟨fresh.1.1, fresh.1.2.1, ?_⟩, fresh.2⟩, ?_⟩
  · exact fresh.1.2.2.mono fun _ outside h => outside h.1
  intro _ _ nz
  exact (nz rfl).elim

/-- Determinism of the response function identifies the returned
pointer with the allocation that avoids all future stack slots. -/
theorem Runtime.fresh (runtime : Runtime p live response base sp low s)
    (path : Allocated p live response base sp low buf n s t) (pos : 0 < n) (bound : n < 2 ^ 31) :
    Heap.Fresh live (UserPermit p.readable) (UserPermit p.writable) 0 0 buf n := by
  obtain ⟨call, back, run, pc, image, _, top, link, size, reply, _, ptr, _⟩ := path
  obtain ⟨answer, result, _, fresh⟩ :=
    runtime call run.reaches pc image top link n pos bound size
  rw [← ptr, Option.some.inj (reply.symm.trans result)]
  exact fresh

end BtcLean.Impl.ISA.X86.Eval.Payload
