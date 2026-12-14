import BtcLean.Impl.ISA.RV64.VerifyCopyPayload

/-!
  # Starting a nonempty stack element on the RV64 copy path

  Checked claims:
  * From a vector allocation return the first nonempty source
    element leads to a request for its exact length.
  * The source remains readable while the caller saves the
    outer pointer and clears the destination.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {p : Permissions} {r regs : Nat → Word} {m : Memory}
  {base sp guard buf : Word} {n : Nat}

/-- From the allocation return, the verifier requests the first
nonempty payload and writes only the saved pointer and new header. -/
theorem startCopyPayload (mapped : Text.Mapped base verdictCode m)
    (safe : DisjointRead sp 24 base verdictCode.size)
    (code : DisjointRead (regs 10) 24 base verdictCode.size)
    (write : Span p.writable sp 720) (aligned : sp.toNat % 8 = 0)
    (live : Live r sp guard regs) (more : regs 27 ≠ regs 22)
    (read : Span p.readable (regs 22) 24) (src : (regs 22).toNat % 8 = 0)
    (separate : DisjointRead sp 24 (regs 22) 24)
    (apart : DisjointRead (regs 10) 24 sp 720)
    (source : DisjointRead (regs 10) 24 (regs 22) 24)
    (out : Span p.writable (regs 10) 24) (dst : (regs 10).toNat % 8 = 0)
    (pos : 0 < n) (limit : n ≤ 520)
    (first : readLE m (regs 22) 8 = buf)
    (last : readLE m (regs 22 + 8) 8 = buf + word n)
    (ex : TextAccess p base verdictCode.size) :
    CheckedArrives p ⟨base + 748, regs, m⟩ (fun t =>
      t.pc = base + 0x20a77c ∧ t.regs 1 = base + 772 ∧ t.regs 10 = word n ∧
      Live r sp guard t.regs ∧ t.regs 25 = word n ∧ t.regs 21 = regs 10 ∧
      (∀ j, j ∈ [18, 22, 26, 27] → t.regs j = regs j) ∧
      Output.Header t.mem (regs 10) 0 0 0 ∧
      readLE t.mem (sp + 16) 8 = regs 10 ∧
      readLE t.mem (regs 22) 8 = buf ∧ readLE t.mem (regs 22 + 8) 8 = buf + word n ∧
      Framed (store64 m (sp + 16) (regs 10)) t.mem (regs 10) 24) := by
  obtain ⟨⟨pc, rs, heap⟩, path, addr, mem, keep, ptr, same⟩ :=
    saveCopyVector mapped safe write aligned live more ex
  dsimp only at addr mem keep ptr same
  subst pc heap
  have frame : Framed m (store64 m (sp + 16) (regs 10)) sp 24 :=
    Framed.write (by decide) (fun _ _ _ => rfl)
  have src' := same 22 (by decide)
  have front : readLE (store64 m (sp + 16) (regs 10)) (regs 22) 8 = buf := by
    exact (frame _ _ (by simpa using separate.field 0 8 (by decide))).trans first
  have back := (frame _ _ (separate.field 8 8 (by decide))).trans last
  obtain ⟨u, run, target, link, size, args, len, held, empty, writes⟩ :=
    requestCopyPayload (path.mapped mapped ex.2) (ptr.symm ▸ code)
      (src'.symm ▸ read) (src'.symm ▸ src) (ptr.symm ▸ out) (ptr.symm ▸ dst) keep
      pos limit (src'.symm ▸ front) (src'.symm ▸ back) ex
  rw [ptr] at empty writes
  refine ⟨u, path.trans run, target, link, size, args, len, (held 21 (by decide)).trans ptr,
    ?_, empty, ?_, ?_, ?_, writes⟩
  · intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl <;> exact (held _ (by decide)).trans (same _ (by decide))
  · erw [writes _ _ (apart.field 16 8 (by decide)), readLE_store64]
  · exact (writes _ _ (by simpa using source.field 0 8 (by decide))).trans front
  · exact (writes _ _ (source.field 8 8 (by decide))).trans back

end BtcLean.Impl.ISA.RV64.Verify
