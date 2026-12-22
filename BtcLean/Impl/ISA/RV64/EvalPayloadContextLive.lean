import BtcLean.Impl.ISA.RV64.EvalPayloadSequenceContext
import BtcLean.Impl.ISA.RV64.StackCopyLive

/-!
  # Extending the RV64 interpreter's live inputs

  The second interpreter may run while the caller holds an extra
  stack. The caller can enlarge the protected set without moving
  the instruction images, operands or library targets.

  Checked claims:
  * Every resolved move remains available under a larger live set.
  * The input context extends to that set with identical permissions.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Payload

open BtcLean.Impl.Btcd.RiscV

variable {p : Permissions} {live more : Word → Prop} {m : Memory} {r : Nat → Word}
  {bias fn sp guard canary data stop : Word} {n : Nat} {program : List UInt8}

/-- Adding protected bytes retains the resolved move and its inputs. -/
theorem AppendLibrary.mono (h : AppendLibrary p live bias fn sp r m n)
    (sub : ∀ x, live x → more x) : AppendLibrary p more bias fn sp r m n := by
  intro bulk
  obtain ⟨entry, code, slot, gap⟩ := h bulk
  exact ⟨entry, code.mono sub, slot.mono sub, gap⟩

/-- All interpreter and helper inputs remain available after the caller
reserves another region. Freshness of later allocations must be proved
separately against the larger set. -/
theorem Sequence.Context.mono
    (h : Sequence.Context p live m r bias fn sp guard canary data stop program)
    (sub : ∀ x, live x → more x) :
    Sequence.Context p more m r bias fn sp guard canary data stop program := by
  have env := h.env
  have site := h.copy
  have reg := site.reserved
  have tbl := h.tables
  exact ⟨h.prog,
    ⟨env.caller.mono sub, env.child.mono sub, env.aligned, env.script.mono sub,
      env.key.mono sub, env.reader.mono sub, ⟨env.alloc.1.mono sub, env.alloc.2⟩,
      env.release.1.mono sub, env.release.2⟩,
    ⟨⟨reg.image.mono sub, reg.frame.mono sub, reg.away, reg.cell, reg.factor,
      fun nz => ⟨(reg.status nz).1.mono sub, (reg.status nz).2⟩⟩, site.copy.mono sub,
      site.separate, site.inv, site.maximum, site.cell.mono sub, site.factor.mono sub⟩,
    h.maximum.mono sub,
    ⟨tbl.maximum, ⟨tbl.overflow.span.mono sub, tbl.overflow.apart, tbl.overflow.mapped⟩,
      tbl.access, tbl.safe, tbl.away⟩,
    h.readable, h.small, h.off, h.away, fun t mem => (h.loader t mem).mono sub⟩

end BtcLean.Impl.ISA.RV64.Eval.Payload
