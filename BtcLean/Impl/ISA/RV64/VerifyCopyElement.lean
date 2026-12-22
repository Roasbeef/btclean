import BtcLean.Impl.ISA.RV64.VerifyCopyDispatch

/-!
  # Publishing one RV64 backup element

  The two paths rejoin before the finish store. Both paths use the
  same pointer and length to publish the new element and advance.

  Checked claims:
  * The destination holds exactly the copied bytes.
  * The verifier retains both cursors and selects the next PC from the source end.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {p : Permissions} {r regs : Nat → Word} {m : Memory}
  {base sp guard buf : Word} {n : Nat} {s t : State}

/-- The verifier has filled one header, advanced both slots and
selected the next block by testing the end of the source vector. -/
def CopiedElement (r regs : Nat → Word) (base sp guard buf : Word) (n : Nat)
    (m : Memory) (t : State) : Prop :=
  t.pc = (if regs 27 = regs 22 + 24 then base + 956 else base + 834) ∧
    Live r sp guard t.regs ∧ t.regs 18 = regs 18 ∧ t.regs 26 = regs 26 ∧
    t.regs 27 = regs 27 ∧ t.regs 21 = regs 21 + 24 ∧ t.regs 22 = regs 22 + 24 ∧
    Output.Filled (StackCopy.prepared m (regs 21) (regs 10) n)
      t.mem (regs 21) (regs 10) (regs 10 + word n) buf n

/-- The common continuation publishes the copied payload, advances
the two cursors and takes the end test with the original limit. -/
theorem finishCopyElement (mapped : Text.Mapped base verdictCode s.mem)
    (safe : DisjointRead (regs 21) 24 base verdictCode.size)
    (write : Span p.writable (regs 21) 24) (aligned : (regs 21).toNat % 8 = 0)
    (target : DisjointRead (regs 10) n (regs 21) 24)
    (held : CopyCursors r regs s.regs sp guard n)
    (pc : s.pc = base + 820) (ptr : s.regs 15 = regs 10)
    (copied : Copy.Prefix (StackCopy.prepared m (regs 21) (regs 10) n)
      s.mem buf (regs 10) n n)
    (ex : TextAccess p base verdictCode.size) :
    CheckedArrives p s (CopiedElement r regs base sp guard buf n m) := by
  obtain ⟨live, witness, stack, stop, dst, src, len⟩ := held
  obtain ⟨t, path, next, mem, kept, key, main, limit, dest, slot⟩ :=
    advanceCopy mapped (dst.symm ▸ safe) (dst.symm ▸ write) (dst.symm ▸ aligned) live ex
  rw [← pc] at path
  rw [stop, src] at next
  rw [dst, ptr, len] at mem
  rw [dst] at dest
  rw [src] at slot
  refine ⟨t, path, next, kept, key.trans witness, main.trans stack, limit.trans stop,
    dest, slot, ?_⟩
  rw [mem]
  exact (StackCopy.prepared_header m (regs 21) (regs 10) n).filled target copied

/-- If the destination slot is separate from both buffers, it holds
the original source bytes when the verifier advances. -/
theorem CopiedElement.holds {xs : List UInt8}
    (h : CopiedElement r regs base sp guard buf xs.length m t)
    (source : DisjointRead (regs 21) 24 buf xs.length)
    (target : DisjointRead (regs 21) 24 (regs 10) xs.length)
    (bytes : ∀ i, ∀ hi : i < xs.length, m (buf + word i) = xs[i].toBitVec) :
    Output.Holds t.mem (regs 21) (regs 10) (regs 10 + word xs.length) xs := by
  obtain ⟨_, _, _, _, _, _, _, hdr, _, copied, last⟩ := h
  refine ⟨hdr, fun i hi => ?_⟩
  exact (last.byte target hi).trans ((copied.2 i hi).trans
    (((StackCopy.prepared_frame m (regs 21) (regs 10) xs.length).byte source hi).trans
      (bytes i hi)))

/-- Only the destination slot and its payload can change. -/
theorem CopiedElement.read {a : Word} {k : Nat}
    (h : CopiedElement r regs base sp guard buf n m t)
    (slot : DisjointRead (regs 21) 24 a k) (dst : DisjointRead (regs 10) n a k) :
    readLE t.mem a k = readLE m a k := by
  obtain ⟨_, _, _, _, _, _, _, filled⟩ := h
  exact (filled.read slot dst).trans (StackCopy.prepared_frame _ _ _ _ a k slot)

end BtcLean.Impl.ISA.RV64.Verify
