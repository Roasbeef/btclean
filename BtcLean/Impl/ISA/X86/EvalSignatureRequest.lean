import BtcLean.Impl.ISA.X86.EvalSignatureMalloc
import BtcLean.Impl.ISA.X86.EvalInsertRequest

/-!
  # The signature growth helper at malloc

  The old size is read from the caller's object after the three
  pushes. The request uses the capacity obtained from the actual
  encoding length.

  Checked claims:
  * The helper reaches the import with both lengths and the saved link.
  * Its writes stay in the 48-byte area below the incoming link.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Signature

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m heap : Memory} {f : Flags} {r : Nat → Word}
  {base sp fs data array atByte script guard : Word} {s t : State} {n h : Nat}

open Scan (Framed)

/-- The local guard and pushed link complete the helper's active frame. -/
def resizeFrame (m : Memory) (sp : Word) (r : Nat → Word) (fs : Word) : Memory :=
  let guard := storeLE 8 (resizeSaves m sp r) (sp + 8) (readLE m (fs + 40) 8)
  storeLE 8 guard (sp - 8) (coreAMD64PrevectorChangeBase + 128)

private theorem resizeSaved (m : Memory) (sp : Word) (r : Nat → Word) :
    Framed m (resizeSaves m sp r) sp 40 := by
  unfold resizeSaves
  iterate 3 apply Framed.write (by decide)
  exact fun _ _ _ => rfl

/-- At the malloc stub the old inline length and requested capacity
are live in R12 and RBP, and RDI holds the allocation size. -/
structure AtMalloc (p : Permissions) (sp : Word) (h n : Nat) (s t : State) : Prop where
  /-- The linked helper has executed the actual call. -/
  path : CheckedTrace p s t
  /-- The destination is the linked malloc stub. -/
  pc : t.pc = coreAMD64MallocPLTBase
  /-- The TLS base survives. -/
  tls : t.fsBase = s.fsBase
  /-- The local frame contains the saved registers, guard and nested link. -/
  mem : t.mem = resizeFrame s.mem sp s.regs s.fsBase
  /-- RSP points to that nested link. -/
  top : t.regs 4 = sp - 8
  /-- The object, new capacity and previous direct count remain in saved registers. -/
  data : t.regs 3 = s.regs 7 ∧ t.regs 5 = word n ∧ t.regs 12 = word h
  /-- The builder's source bounds and count are intact. -/
  kept : t.regs 13 = s.regs 13 ∧ t.regs 14 = s.regs 14 ∧ t.regs 15 = s.regs 15
  /-- The requested size is the new capacity. -/
  count : t.regs 7 = word n

/-- No byte above the new stack frame is written by this path. -/
theorem AtMalloc.frame (req : AtMalloc p sp h n s t) : Framed s.mem t.mem (sp - 8) 48 := by
  rw [req.mem]
  intro a k gap
  have sub : DisjointRead sp 40 a k := by
    have part := gap.storeField 8 40 (by decide)
    change DisjointRead (sp - 8 + 8) 40 a k at part
    rwa [BitVec.sub_add_cancel] at part
  rw [resizeFrame, DisjointRead.read_store (show DisjointRead (sp - 8) 8 a k from
    fun i hi => le_trans (by decide) (gap i hi))]
  apply (Framed.write (by decide) (resizeSaved s.mem sp s.regs)) _ _ sub

/-- The reached request comes from the measured direct count and the actual
capacity argument, with the script size and TLS guard outside the spills. -/
theorem resizeRequest
    (code : Mapped coreAMD64PrevectorChangeBase coreAMD64PrevectorChange s.mem)
    (ex : UserSpan p.executable coreAMD64PrevectorChangeBase coreAMD64PrevectorChange.size)
    (pc : s.pc = coreAMD64PrevectorChangeBase)
    (rsp : s.regs 4 = sp + 40) (write : UserSpan p.writable sp 40)
    (link : UserSpan p.writable (sp - 8) 8)
    (cap : s.regs 6 = word n) (large : 28 < n) (limit : n ≤ 784) (small : h ≤ 3)
    (size : readLE s.mem (s.regs 7 + 28) 4 = word h)
    (access : UserSpan p.readable (s.regs 7 + 28) 4)
    (tls : UserSpan p.readable (s.fsBase + 40) 8)
    (count : DisjointRead sp 40 (s.regs 7 + 28) 4)
    (canary : DisjointRead sp 40 (s.fsBase + 40) 8) :
    ∃ t, AtMalloc p sp h n s t := by
  obtain ⟨_, u, begin, next, seg, mem, top, dst, arg, obj, lo, len, hi⟩ :=
    resizeSave (fs := s.fsBase) (f := s.flags) code ex rsp write
  rw [addZero, ← pc] at begin
  have trace : CheckedTrace p s u := begin
  have frame : Framed s.mem u.mem sp 40 := by rw [mem]; exact resizeSaved _ _ _
  obtain ⟨_, t, call, target, fs, changes, rsp', bx, bp, request, old, a, b, c⟩ :=
    resizeCall (fs := u.fsBase) (f := u.flags) (preserve trace code ex) ex top write link obj
      (arg.trans cap) large limit small ((frame _ _ count).trans size) access (seg.symm ▸ tls)
  rw [← next] at call
  refine ⟨t, trace.trans call, target, fs.trans seg, ?_, rsp',
    ⟨bx.trans dst, bp, old⟩, ⟨a.trans lo, b.trans len, c.trans hi⟩, request⟩
  rw [changes, seg, frame _ _ canary, mem]
  rfl

end BtcLean.Impl.ISA.X86.Eval.Signature
