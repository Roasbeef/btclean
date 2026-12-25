import BtcLean.Impl.ISA.CoreWitnessImages
import BtcLean.Impl.ISA.RV64.CoreEvalCode
import BtcLean.Impl.ISA.RV64.CoreSession

/-!
  # The code for witness programs on RV64

  VerifyWitnessProgram and the functions that only it and VerifyScript's
  witness branch call lie at fixed linked addresses. The rest of the
  interpreter is listed separately.

  Checked claims:
  * The code is still mapped as long as a routine changes only its frame
    and its own storage.
-/

namespace BtcLean.Impl.ISA.RV64.CoreWitness

open BtcLean.Impl.Btcd.RiscV (Word Memory State)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open CoreSpend (Data Session writeApart)

/-- The linked functions for witness programs. -/
inductive Code where
  /-- VerifyWitnessProgram. -/
  | program
  /-- ExecuteWitnessScript. -/
  | script
  /-- The resize of the script stack. -/
  | resize
  /-- The insertion into a script. -/
  | insert
  /-- The release of a byte vector. -/
  | release
  /-- The test for the pay-to-anchor program. -/
  | anchor

/-- The linked entry. -/
def Code.base : Code → Word
  | .program => coreRV64VerifyWitnessProgramBase
  | .script => coreRV64ExecuteWitnessScriptBase
  | .resize => coreRV64StackResizeBase
  | .insert => coreRV64ScriptInsertBase
  | .release => coreRV64VectorReleaseBase
  | .anchor => coreRV64IsPayToAnchorBase

/-- The linked bytes. -/
def Code.image : Code → Array (BitVec 8)
  | .program => coreRV64VerifyWitnessProgram
  | .script => coreRV64ExecuteWitnessScript
  | .resize => coreRV64StackResize
  | .insert => coreRV64ScriptInsert
  | .release => coreRV64VectorRelease
  | .anchor => coreRV64IsPayToAnchor

/-- All functions for witness programs are mapped and executable. -/
def Linked (p : Permissions) (m : Memory) : Prop :=
  ∀ k : Code, Mapped k.base k.image m ∧ TextAccess p k.base k.image.size

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base m heap : Memory} {cell : Word} {mine rs : List (Word × Nat)} {k : Nat}

/-- Storage calls and stores to writable ranges preserve the code. -/
theorem Linked.keeps (h : Linked p m) (keep : H.Keeps rs m heap)
    (own : ∀ r ∈ rs, Span p.writable r.1 r.2) : Linked p heap := fun k =>
  ⟨keep.mapped (fun i lt => by
    by_contra free
    exact p.protectedCode _ ((h k).2.2.2 i lt) (H.usable _ _ free).2)
    (fun r mem => writeApart (own r mem) (h k).2.2) (h k).1, (h k).2⟩

/-- Stores to writable ranges preserve the code. -/
theorem Linked.changes (h : Linked p m) (keep : Changes rs m heap)
    (own : ∀ r ∈ rs, Span p.writable r.1 r.2) : Linked p heap := fun k =>
  ⟨keep.mapped (fun r mem => writeApart (own r mem) (h k).2.2) (h k).1, (h k).2⟩

/-- Checked instructions preserve the code. -/
theorem Linked.trace {s t : State} (h : Linked p s.mem) (path : CheckedTrace p s t) :
    Linked p t.mem := fun k => ⟨path.mapped (h k).1 (h k).2.2, (h k).2⟩

/-- The code is mapped at every point of a routine's work. -/
theorem Linked.work (h : Linked p base) (ses : Session p H lib S base cell)
    (work : HeapWork H S base m mine k) : Linked p m :=
  h.keeps work.keeps fun _ mem => List.mem_singleton.mp mem ▸ ses.write

end BtcLean.Impl.ISA.RV64.CoreWitness
