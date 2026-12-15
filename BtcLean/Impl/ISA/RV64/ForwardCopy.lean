import BtcLean.Impl.ISA.Core.Copy
import BtcLean.Impl.ISA.RV64.BlockWindow
import BtcLean.Impl.ISA.RV64.EvalReaderVector

/-!
  # Finite RV64 byte-copy loops in linked code

  Core emits the same forward loop with different cursor registers
  in the signature helper and the script builder. Each instance checks
  the linked body for one arbitrary state. The induction below supplies
  its permissions and its instruction bytes before and after the store.

  Checked claims:
  * A positive, bounded copy with separate buffers takes a finite
    checked path to the exit and preserves every read outside the output.
  * The destination contains the original bytes. Only the two cursors
    and a temporary register may change.
-/

namespace BtcLean.Impl.ISA.RV64.ForwardCopy

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {r : Nat → Word} {m : Memory} {code : Array (BitVec 8)}
  {base pc done src dst : Word} {n fromReg toReg tmp limit : Nat}

/-- One iteration writes the source byte to the destination, increments the
two pointers and branches on the updated destination pointer. -/
def Step (pc done : Word) (fromReg toReg tmp limit : Nat)
    (r : Nat → Word) (m : Memory) (t : State) : Prop :=
  t.pc = (if r limit = r toReg + 1 then done else pc) ∧
  t.mem = storeLE 1 m (r toReg) (readLE m (r fromReg) 1) ∧
  t.regs fromReg = r fromReg + 1 ∧ t.regs toReg = r toReg + 1 ∧
  ∀ j, j ∉ [fromReg, toReg, tmp] → t.regs j = r j

private def progress (pc done src dst : Word) (n fromReg toReg tmp : Nat)
    (r : Nat → Word) (m : Memory) (i : Nat) (t : State) : Prop :=
  t.pc = (if n = i then done else pc) ∧ Core.Copy.Prefix m t.mem src dst n i ∧
  t.regs fromReg = src + word i ∧ t.regs toReg = dst + word i ∧
  ∀ j, j ∉ [fromReg, toReg, tmp] → t.regs j = r j

/-- A checked iteration for the actual code suffices to copy every byte and
reach the exit with both pointers advanced exactly by the length. -/
theorem run (mapped : Text.Mapped base code m) (ex : TextAccess p base code.size)
    (read : Span p.readable src n) (write : Span p.writable dst n)
    (apart : DisjointRead dst n src n) (pos : 0 < n) (bound : n < 2 ^ 31)
    (start : r fromReg = src) (output : r toReg = dst) (stop : r limit = dst + word n)
    (fixed : limit ∉ [fromReg, toReg, tmp])
    (body : ∀ (a : Nat → Word) (heap : Memory),
      Text.Mapped base code heap →
      Text.Mapped base code (storeLE 1 heap (a toReg) (readLE heap (a fromReg) 1)) →
      DataAccess p.readable (a fromReg) 1 → DataAccess p.writable (a toReg) 1 →
      CheckedArrives p ⟨pc, a, heap⟩ (Step pc done fromReg toReg tmp limit a heap)) :
    CheckedArrives p ⟨pc, r, m⟩ (fun t =>
      t.pc = done ∧ Core.Copy.Prefix m t.mem src dst n n ∧
      t.regs fromReg = src + word n ∧ t.regs toReg = dst + word n ∧
      ∀ j, j ∉ [fromReg, toReg, tmp] → t.regs j = r j) := by
  let inv := progress pc done src dst n fromReg toReg tmp r m
  have init : inv 0 ⟨pc, r, m⟩ :=
    ⟨(ite_eq_right pos.ne').symm, Core.Copy.start, by simpa [word] using start,
      by simpa [word] using output, fun _ _ => rfl⟩
  have next : ∀ i, i < n → ∀ t, inv i t → CheckedArrives p t (inv (i + 1)) := by
    rintro i hi ⟨here, a, heap⟩ ⟨atHead, prefixOk, fromPtr, toPtr, regs⟩
    dsimp only at atHead prefixOk fromPtr toPtr regs
    rw [ite_eq_right hi.ne'] at atHead
    subst here
    have last := (regs limit fixed).trans stop
    have safe := Eval.writableApart write ex.2
    have step := prefixOk.advance apart bound hi
    obtain ⟨u, path, site, mem, source, dest, kept⟩ :=
      body a heap (prefixOk.1.mapped safe mapped)
        (by rw [toPtr, fromPtr]; exact step.1.mapped safe mapped)
        (by rw [fromPtr]; exact ⟨Nat.mod_one _, read.field i 1 hi⟩)
        (by rw [toPtr]; exact ⟨Nat.mod_one _, write.field i 1 hi⟩)
    simp only [last, toPtr, BitVec.add_assoc, Core.Copy.succWord,
      Core.Copy.ptr_eq dst bound hi] at site
    rw [toPtr, fromPtr] at mem
    exact ⟨u, path, site, mem.symm ▸ step,
      by rw [source, fromPtr, BitVec.add_assoc, Core.Copy.succWord],
      by rw [dest, toPtr, BitVec.add_assoc, Core.Copy.succWord],
      fun j hj => (kept j hj).trans (regs j hj)⟩
  obtain ⟨t, path, finish, copied⟩ :=
    Core.Copy.run (n := n) (rel := CheckedStep p) inv _ init next
  exact ⟨t, path, by simpa only [ite_true] using finish, copied⟩

/-- Decode both blocks of a forward byte loop and prove the transfer, the
cursor updates and register preservation without listing instructions. -/
scoped macro "rv_copy_step " ex:ident : tactic =>
  `(tactic|
    (intro a heap before after read write
     rv_window before $ex
     have back (q : Word) : q + (1 + -1) = q := by simp
     rw [back]
     refine ⟨read, write, ?_⟩
     rv_window after $ex
     refine ⟨_, .refl, ?_, rfl, rfl, rfl, ?_⟩
     · dsimp only
       simp only [bne_iff_ne, ne_eq, ite_not]
       split <;> first | rfl | (split <;> first | rfl | grind)
     · intro j hj
       simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
       simp (disch := omega) only [put_apply, ite_eq_right]))

end BtcLean.Impl.ISA.RV64.ForwardCopy
