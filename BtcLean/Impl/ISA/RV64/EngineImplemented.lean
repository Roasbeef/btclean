import BtcLean.Impl.ISA.RV64.EngineLateAgrees
import BtcLean.Impl.ISA.RV64.HashImplemented

/-!
  # NewEngine and Execute with the code of the hash functions on RV64

  The theorems on btcd's engine take the hash functions from a library that follows their
  contracts. This module replaces the library with the linked code. The statement for the
  caller stays the same, but a run now also passes through the instructions of SHA-1, SHA-256,
  RIPEMD-160 and Hash160, and the remaining library is the Go runtime.

  Checked claims:
  * `AgreesLate.implements`: if the code of the hash functions is in memory and no answer of
    the runtime damages it, then NewEngine and Execute give the same verdict without any
    contract for a hash function.
-/

namespace BtcLean.Impl.ISA.RV64.NewEngine

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.ISA.RV64.Execute (invoke)
open BtcLean.Impl.ISA.RV64.HashMachine (implement library_contained)
open BtcLean.Impl.ISA.RV64.Runtime (Usable library)
open BtcLean.Impl.ISA.RV64.Wide (Contained Frozen)
open BtcLean.Impl.ISA.SpendImages

/-- NewEngine and Execute give `verdict` to a caller that accepts a spend exactly if both return
nil errors. NewEngine starts with the registers `r` and the memory `m`. First `respond` answers
its calls. If the caller passes no cached hashes, then `lib` answers from the place where
NewEngine computes them. All instructions of the pinned binary that this run reaches belong to
the run, also those of its hash functions. -/
def Implements (p : Permissions) (lib : Library) (respond : State → Option State)
    (more : List Word) (r : Nat → Word) (m : Memory) (old : Word) (verdict : Bool) : Prop :=
  Wide.Leads p (answers respond more) ⟨btcdRV64NewEngineBase, r, m⟩ fun w =>
    Failed r w ∧ verdict = false ∨ Wide.Leads p lib w fun t =>
      Opened r t ∧ ∀ ra, Wide.Leads p lib (invoke t ra) (Judged r old ra verdict)

variable {p q : Permissions} {A : GoBump writerAssert} {respond : State → Option State}
  {more : List Word} {r : Nat → Word} {m : Memory} {old : Word} {verdict : Bool}

/-- The code of the hash functions replaces their contracts. -/
theorem AgreesLate.implements
    (h : AgreesLate p (library (hashing p A.strict) p A) respond more r m old verdict)
    (prog : HashProgram q m) (loose : p.Looser q)
    (grants : ∀ x, q.writable x ↔ p.writable x ∨ A.Record x) (u : Usable p A) (marks : A.marks)
    (spares : Contained q (answers respond more)) :
    Implements p (Runtime.runtime p A) respond more r m old verdict := by
  refine ((Wide.Leads.of h).kept loose spares).mono fun w ⟨done, same⟩ => done.imp_right fun h => ?_
  have prog := prog.frozen same
  have run := (Wide.Leads.of h).kept loose (library_contained grants)
  refine (implement run prog loose grants u marks).mono fun t ⟨⟨opened, next⟩, same⟩ =>
    ⟨opened, fun ra => ?_⟩
  exact implement (.of (next ra)) (prog.frozen same) loose grants u marks

end BtcLean.Impl.ISA.RV64.NewEngine
