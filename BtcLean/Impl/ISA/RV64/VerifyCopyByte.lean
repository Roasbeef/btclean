import BtcLean.Impl.ISA.RV64.VerifyCopyElement

/-!
  # Copying a single RV64 P2SH stack item

  Checked claims:
  * After the one-byte allocation the verifier copies the payload
    inline and advances the destination cursor to the end.
  * For a one-item source the next block installs the saved stack.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {p : Permissions} {r regs : Nat → Word} {m : Memory}
  {base sp guard buf : Word}

/-- After the allocator returns, the linked verifier initializes
the new vector, copies one source byte and finishes the only element. -/
theorem copySingle (mapped : Text.Mapped base verdictCode m)
    (safe : DisjointRead (regs 21) 24 base verdictCode.size)
    (read : Span p.readable (regs 22) 24) (src : (regs 22).toNat % 8 = 0)
    (write : Span p.writable (regs 21) 24) (aligned : (regs 21).toNat % 8 = 0)
    (input : Span p.readable buf 1) (space : Span p.writable (regs 10) 1)
    (apart : DisjointRead (regs 10) 1 buf 1)
    (source : DisjointRead (regs 21) 24 (regs 22) 24)
    (target : DisjointRead (regs 10) 1 (regs 21) 24)
    (live : Live r sp guard regs) (len : regs 25 = 1) (stop : regs 27 = regs 22 + 24)
    (first : readLE m (regs 22) 8 = buf)
    (last : readLE m (regs 22 + 8) 8 = buf + 1)
    (ex : TextAccess p base verdictCode.size) :
    CheckedArrives p ⟨base + 772, regs, m⟩ (fun t =>
      t.pc = base + 956 ∧ Live r sp guard t.regs ∧
      t.regs 18 = regs 18 ∧ t.regs 26 = regs 26 ∧
      Output.Filled (StackCopy.prepared m (regs 21) (regs 10) 1)
        t.mem (regs 21) (regs 10) (regs 10 + 1) buf 1) := by
  obtain ⟨s, path, held, site⟩ :=
    dispatchCopy (n := 1) mapped safe read src write aligned input space apart source
      live len (by decide) (by decide) first last ex
  rw [ite_eq_left rfl] at site
  obtain ⟨pc, ptr, copied⟩ := site
  obtain ⟨t, tail, next, kept, witness, stack, _, _, _, done⟩ :=
    finishCopyElement (path.mapped mapped ex.2) safe write aligned target held pc ptr copied ex
  rw [ite_eq_left stop] at next
  exact ⟨t, path.trans tail, next, kept, witness, stack, done⟩

end BtcLean.Impl.ISA.RV64.Verify
