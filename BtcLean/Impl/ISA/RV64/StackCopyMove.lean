import BtcLean.Impl.ISA.RV64.MemmoveRuntime
import BtcLean.Impl.ISA.RV64.StackCopy

/-!
  # Joining the two RV64 stack element copy paths

  The constructor copies a single byte itself. Larger elements go
  through the relocation-checked memmove stub. The destination is
  a fresh allocation outside the live source and saved words.

  Checked claims:
  * Both paths reach the same continuation and preserve live bytes.
  * The destination holds the original input bytes in order.
  * The only external response is the resolved memmove on a payload
    of at least two bytes.
-/

namespace BtcLean.Impl.ISA.RV64.StackCopy

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word Keeps)

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop} {response : State → Option State}
  {fn bias base sp guard fresh buf ptr : Word} {n : Nat}
  {s t u : State} {m : Memory} {r : Nat → Word}

/-- The checked trace copies one byte itself or reaches a single
library response with the recorded arguments and link. -/
def ViaCopy (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (base fn sp buf ptr : Word) (n : Nat) (s t : State) : Prop :=
  if n = 1 then CheckedTrace p s t else
    Memmove.Via p live response fn (base + 196) sp buf ptr n s t

variable {beginPtr endPtr capacity dest : Word}

/-- The constructor resumes with the same preserved register values,
every source byte at its destination and the live input memory intact. -/
def CopiedAt (live : Word → Prop) (base sp guard beginPtr endPtr capacity dest fresh buf ptr : Word)
    (n : Nat)
    (r : Nat → Word) (m : Memory) (t : State) : Prop :=
  t.pc = base + 196 ∧ CopyingAt sp guard beginPtr endPtr capacity dest fresh ptr n r t.regs ∧
  Keeps live (prepared m fresh ptr n) t.mem ∧
    ∀ i, i < n → t.mem (ptr + word i) = (prepared m fresh ptr n) (buf + word i)

/-- Preserving the ABI registers preserves every value that the
constructor needs to publish the element. -/
theorem CopyingAt.after
    (held : CopyingAt sp guard beginPtr endPtr capacity dest fresh ptr n r s.regs)
    (resume : GetOp.Resumes live s t) :
    CopyingAt sp guard beginPtr endPtr capacity dest fresh ptr n r t.regs := by
  simp (disch := decide) only [CopyingAt, Kept, resume.2.1]
  exact held

/-- The first insertion resumes with no earlier range and the
fresh item at the beginning of the new allocation. -/
def Copied (live : Word → Prop) (base sp guard fresh buf ptr : Word) (n : Nat)
    (r : Nat → Word) (m : Memory) (t : State) : Prop :=
  CopiedAt live base sp guard 0 0 1 fresh fresh buf ptr n r m t

/-- Preserving the ABI registers preserves every value that the
constructor needs to publish the element. -/
theorem Copying.after (held : Copying sp guard fresh ptr n r s.regs)
    (resume : GetOp.Resumes live s t) : Copying sp guard fresh ptr n r t.regs :=
  CopyingAt.after (beginPtr := 0) (endPtr := 0) (capacity := 1) (dest := fresh)
    (fresh := fresh) (sp := sp) (guard := guard) (ptr := ptr) (n := n) (r := r) held resume

private theorem single {out : Memory} (copy : Copy.Prefix m out buf ptr 1 1)
    (free : Span (fun a => ¬live a) ptr 1) : Keeps live m out := by
  intro a ha
  have apart : DisjointRead ptr 1 a 1 := by
    intro i hi
    have eq : i = 0 := by omega
    subst i
    by_contra! hit
    have bad := free.2 _ hit
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm ptr,
      BitVec.sub_add_cancel, BitVec.add_zero] at bad
    exact bad ha
  simpa using copy.1.byte apart (i := 0) (by decide)

/-- The linked copy path reaches the publication code with all bytes
copied and the saved state intact. The resolved import is needed only
for the bulk case. -/
theorem transferAt
    (path : CheckedTrace p s t)
    (site : CopySiteAt (bias + coreRV64StackCopyBase) sp guard beginPtr endPtr capacity
      dest fresh buf ptr n r m t)
    (align : (bias + coreRV64StackCopyBase).toNat % 2 = 0)
    (aligned : sp.toNat % 16 = 0) (pos : 0 < n) (bound : n ≤ 520)
    (read : Span p.readable buf n) (source : Span live buf n)
    (write : Span p.writable ptr n) (free : Span (fun a => ¬live a) ptr n)
    (bulk : 1 < n → Memmove.Resolved p bias fn t.mem ∧ Memmove.Runtime p live fn response) :
    ∃ u, ViaCopy p live response (bias + coreRV64StackCopyBase) fn sp buf ptr n s u ∧
      CopiedAt live (bias + coreRV64StackCopyBase) sp guard beginPtr endPtr capacity dest
        fresh buf ptr n r m u := by
  obtain ⟨held, branch⟩ := site
  unfold ViaCopy
  by_cases one : n = 1
  · subst n
    rw [ite_eq_left rfl] at branch
    obtain ⟨pc, bytes⟩ := branch
    exact ⟨t, by rw [ite_eq_left rfl]; exact path, pc, held, single bytes free, bytes.2⟩
  rw [ite_eq_right one] at branch
  obtain ⟨pc, link, dst, src, len, same⟩ := branch
  rw [Memmove.copy_address] at pc
  have top := held.1.1
  have many : 1 < n := by omega
  obtain ⟨loaded, runtime⟩ := bulk many
  have even : t.regs 1 &&& ~~~1 = t.regs 1 := by
    rw [link]
    exact Guard.aligned_add align (by decide)
  obtain ⟨u, run, result⟩ := Memmove.invoke loaded runtime (top.symm ▸ aligned) even len
    many bound (src.symm ▸ read) (src.symm ▸ source) (dst.symm ▸ write) (dst.symm ▸ free)
  have eta : (⟨bias + SpendImages.coreRV64MemmovePLTBase, t.regs, t.mem⟩ : State) = t := by
    rw [← pc]
  rw [eta] at run result
  rw [link, top, src, dst] at run
  obtain ⟨resume, _, bytes⟩ := result
  rw [src, dst, same] at bytes
  refine ⟨u, ?_, resume.1.trans link, held.after resume, ?_, bytes⟩
  · rw [ite_eq_right one]
    exact run.prepend path
  · rw [← same]
    exact resume.2.2

/-- For the first insertion the destination allocation begins at
the first and only element. -/
theorem transfer
    (path : CheckedTrace p s t)
    (site : CopySite (bias + coreRV64StackCopyBase) sp guard fresh buf ptr n r m t)
    (align : (bias + coreRV64StackCopyBase).toNat % 2 = 0)
    (aligned : sp.toNat % 16 = 0) (pos : 0 < n) (bound : n ≤ 520)
    (read : Span p.readable buf n) (source : Span live buf n)
    (write : Span p.writable ptr n) (free : Span (fun a => ¬live a) ptr n)
    (bulk : 1 < n → Memmove.Resolved p bias fn t.mem ∧ Memmove.Runtime p live fn response) :
    ∃ u, ViaCopy p live response (bias + coreRV64StackCopyBase) fn sp buf ptr n s u ∧
      Copied live (bias + coreRV64StackCopyBase) sp guard fresh buf ptr n r m u :=
  transferAt (beginPtr := 0) (endPtr := 0) (capacity := 1) (dest := fresh)
    (fresh := fresh) (r := r) (m := m) (guard := guard) path site align aligned pos bound
    read source write free bulk

end BtcLean.Impl.ISA.RV64.StackCopy
