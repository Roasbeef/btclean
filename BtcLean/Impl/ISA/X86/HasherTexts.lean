import BtcLean.Impl.ISA.X86.CoreShaService
import BtcLean.Impl.ISA.X86.WitnessHashFrame

/-!
  # The mapped code of several x86-64 routines and the hash services

  A routine that calls other routines needs the code of all of them. This
  condition does not depend on a stack frame.

  Checked claims:
  * Writes to writable ranges keep all code mapped.
  * A list of routines can be reduced to some of them.
-/

namespace BtcLean.Impl.ISA.X86.Hasher

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions)
open CoreSha (Service)

/-- The code of the listed routines and of the hash services. -/
structure Texts (codes : List (Word × Array (BitVec 8))) (p : Permissions) (m : Memory) :
    Prop where
  /-- The routines. -/
  routines : ∀ c ∈ codes, Mapped c.1 c.2 m ∧ UserSpan p.executable c.1 c.2.size
  /-- The services that hash. -/
  services : ∀ k : Service, Mapped k.base k.code m ∧ UserSpan p.executable k.base k.code.size

variable {codes some : List (Word × Array (BitVec 8))} {p : Permissions} {m heap : Memory}
  {rs : List (Word × Nat)}

/-- The code survives writes to writable ranges. -/
theorem Texts.after (h : Texts codes p m) (keep : Changes rs m heap)
    (own : ∀ r ∈ rs, UserSpan p.writable r.1 r.2) : Texts codes p heap := by
  have apart {b : Word} {k : Nat} (ex : UserSpan p.executable b k) : Clear rs b k :=
    fun r mem => Eval.WitnessHash.codeAway (own r mem) ex
  exact ⟨fun c mem => ⟨keep.mapped (apart (h.routines c mem).2) (h.routines c mem).1,
      (h.routines c mem).2⟩,
    fun k => ⟨keep.mapped (apart (h.services k).2) (h.services k).1, (h.services k).2⟩⟩

/-- Some of the routines. -/
theorem Texts.part (h : Texts codes p m) (sub : ∀ c ∈ some, c ∈ codes) : Texts some p m :=
  ⟨fun c mem => h.routines c (sub c mem), h.services⟩

end BtcLean.Impl.ISA.X86.Hasher
