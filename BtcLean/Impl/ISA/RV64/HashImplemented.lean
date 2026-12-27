import BtcLean.Impl.ISA.RV64.HashSum

/-!
  # The Go runtime runs btcd's hash functions on RV64

  The spend theorems use a library that answers the calls of the hash functions, and the
  runtime answers all other calls. This module replaces the first library by the linked code of
  the hash functions, so that only the runtime is left.

  Checked claims:
  * From every legal call of a hash function the linked code, with the runtime, returns a legal
    reply.
  * A run with both libraries is also a run with the runtime alone, if the code of the hash
    functions is loaded at its start.
-/

namespace BtcLean.Impl.ISA.RV64.HashMachine

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.RV64.Runtime (Usable runtime library plan Kept)
open BtcLean.Impl.ISA.SpendImages
open Wide

variable {p q : Permissions} {A : GoBump writerAssert} {s : State} {post : State → Prop}

/-- Every legal call runs to a legal reply. -/
theorem leads_hashing (prog : HashProgram q s.mem) (loose : p.Looser q)
    (grants : ∀ x, q.writable x ↔ p.writable x ∨ A.Record x) (u : Usable p A) (marks : A.marks)
    (ask : HashAsked p A.strict s) :
    Leads p (runtime p A) s (HashReplied p A.strict s) := by
  have code := prog.within loose
  cases ask with
  | write enter sink fits size room legal source clear deep =>
    exact leads_write code marks enter sink fits size room legal source clear deep
  | sum enter sink fits nil room deep =>
    exact leads_sum prog loose grants u marks enter sink fits nil room deep
  | single entry slots even frame fits size room legal source deep =>
    exact leads_single code marks entry slots even frame fits size room legal source deep

/-- The runtime changes only writable bytes and its records. -/
theorem runtime_frozen (grants : ∀ x, q.writable x ↔ p.writable x ∨ A.Record x) {t : State}
    (kept : Kept p A s.mem t.mem) : Frozen q s.mem t.mem := fun x no =>
  kept.1 x (fun write => no ((grants x).mpr (.inl write)))
    fun mine => no ((grants x).mpr (.inr mine))

/-- The code of the hash functions replaces the library with their contracts. -/
theorem implement (run : Leads p (library (hashing p A.strict) p A) s post)
    (prog : HashProgram q s.mem) (loose : p.Looser q)
    (grants : ∀ x, q.writable x ↔ p.writable x ∨ A.Record x) (u : Usable p A) (marks : A.marks) :
    Leads p (runtime p A) s post := by
  have all : Frozen q s.mem s.mem → Leads p (runtime p A) s post := by
    refine run (fun t => Frozen q s.mem t.mem → Leads p (runtime p A) t post)
      (fun _ h _ => .done h)
      (fun _ _ path next same =>
        Served.code path (next (same.trans ((Trace.frozen path).looser loose))))
      fun t ready _ next same => ?_
    rcases ready with ⟨none, ask⟩ | ⟨some', n, v, eq, fits⟩
    · refine (leads_hashing (prog.frozen same) loose grants u marks ask).bind fun v reply => ?_
      exact next v ⟨fun _ => reply, fun no => absurd none no⟩ (same.trans fun x no =>
        reply.fixed x (fun write => no ((grants x).mpr (.inl write)))
          fun mine => no ((grants x).mpr (.inr mine)))
    · refine .call ⟨n, v, eq, fits⟩ ⟨v, n, eq, fits⟩ fun w reply => ?_
      obtain ⟨k, _, fits'⟩ := id reply
      exact next w ⟨fun none => absurd none some', fun _ => reply⟩
        (same.trans (runtime_frozen grants fits'.2))
  exact all .refl

/-- No answer of the library damages the code. -/
theorem library_contained (grants : ∀ x, q.writable x ↔ p.writable x ∨ A.Record x) :
    Contained q (library (hashing p A.strict) p A) := by
  rintro s t (⟨none, -⟩ | ⟨some', -⟩) reply
  · exact fun x no => (reply.1 none).fixed x (fun write => no ((grants x).mpr (.inl write)))
      fun mine => no ((grants x).mpr (.inr mine))
  · obtain ⟨n, -, fits⟩ := reply.2 some'
    exact runtime_frozen grants fits.2

end BtcLean.Impl.ISA.RV64.HashMachine
