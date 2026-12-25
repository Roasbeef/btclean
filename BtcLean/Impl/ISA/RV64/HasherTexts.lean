import BtcLean.Impl.ISA.RV64.HasherEnv

/-!
  # The linked code of nested routines

  A routine that calls other routines needs the code of all of them. The
  list gives the entry and the linked bytes of each one.

  Checked claims:
  * The code survives writes to writable ranges.
-/

namespace BtcLean.Impl.ISA.RV64.Hasher

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open CoreSha (Service)

/-- The code of the listed routines and of the hash services. -/
structure Texts (codes : List (Word × Array (BitVec 8))) (p : Permissions) (m : Memory) :
    Prop where
  /-- The routines. -/
  routines : ∀ c ∈ codes, Mapped c.1 c.2 m ∧ TextAccess p c.1 c.2.size
  /-- The services that hash and copy. -/
  services : ∀ k : Service, Mapped k.base k.code m ∧ TextAccess p k.base k.code.size

variable {codes : List (Word × Array (BitVec 8))} {p : Permissions} {m heap : Memory}
  {rs : List (Word × Nat)}

/-- The code survives writes to writable ranges. -/
theorem Texts.after (h : Texts codes p m) (keep : Changes rs m heap)
    (own : ∀ r ∈ rs, Span p.writable r.1 r.2) : Texts codes p heap := by
  have apart {b : Word} {k : Nat} (ex : Span p.executable b k) : Clear rs b k :=
    fun r mem => Eval.WitnessHash.codeAway (own r mem) ex
  exact ⟨fun c mem => ⟨keep.mapped (apart (h.routines c mem).2.2) (h.routines c mem).1,
      (h.routines c mem).2⟩,
    fun k => ⟨keep.mapped (apart (h.services k).2.2) (h.services k).1, (h.services k).2⟩⟩

end BtcLean.Impl.ISA.RV64.Hasher
