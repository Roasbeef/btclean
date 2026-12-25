import BtcLean.Impl.ISA.CoreWitnessImages
import BtcLean.Impl.ISA.StackBlock
import BtcLean.Impl.ISA.X86.InterpreterLinked
import BtcLean.Impl.ISA.X86.StackRoom

/-!
  # The code for witness programs on x86-64

  VerifyWitnessProgram and the functions that only it and VerifyScript's
  witness branch call lie at fixed linked addresses. The rest of the
  interpreter is listed separately.

  Checked claims:
  * The code is still mapped as long as a routine changes only its frame
    and its own storage.
-/

namespace BtcLean.Impl.ISA.X86.Witness

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig (Session)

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
  | .program => coreAMD64VerifyWitnessProgramBase
  | .script => coreAMD64ExecuteWitnessScriptBase
  | .resize => coreAMD64StackResizeBase
  | .insert => coreAMD64ScriptInsertBase
  | .release => coreAMD64VectorReleaseBase
  | .anchor => coreAMD64IsPayToAnchorBase

/-- The linked bytes. -/
def Code.image : Code → Array (BitVec 8)
  | .program => coreAMD64VerifyWitnessProgram
  | .script => coreAMD64ExecuteWitnessScript
  | .resize => coreAMD64StackResize
  | .insert => coreAMD64ScriptInsert
  | .release => coreAMD64VectorRelease
  | .anchor => coreAMD64IsPayToAnchor

/-- All functions for witness programs are mapped and executable. -/
def Linked (p : Permissions) (m : Memory) : Prop :=
  ∀ k : Code, Mapped k.base k.image m ∧ UserSpan p.executable k.base k.image.size

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base m heap : Memory} {fs : Word} {mine rs : List (Word × Nat)} {k : Nat}

/-- Storage calls and stores to writable ranges preserve the code. -/
theorem Linked.keeps (h : Linked p m) (keep : H.Keeps rs m heap)
    (own : ∀ r ∈ rs, UserSpan p.writable r.1 r.2) : Linked p heap := fun k =>
  ⟨keep.mapped (fun i lt => by
    by_contra free
    exact p.protectedCode _ ((h k).2.2 i lt).2 (H.usable _ _ free).2.2)
    (fun r mem => (own r mem).apart (h k).2) (h k).1, (h k).2⟩

/-- Stores to writable ranges preserve the code. -/
theorem Linked.changes (h : Linked p m) (keep : Changes rs m heap)
    (own : ∀ r ∈ rs, UserSpan p.writable r.1 r.2) : Linked p heap := fun k =>
  ⟨keep.mapped (fun r mem => (own r mem).apart (h k).2) (h k).1, (h k).2⟩

/-- Stores to a routine's frame preserve the code. -/
theorem Linked.slots {sp : Word} {depth size up : Nat} {os : List (Word × Nat)} (h : Linked p m)
    (room : StackRoom p depth size up sp) (keep : Changes (StackBlock.spots sp os) m heap)
    (fit : ∀ o ∈ os, (o.1 + BitVec.ofNat 64 depth).toNat + o.2 ≤ depth + size) :
    Linked p heap := by
  refine h.changes keep fun r mem => ?_
  obtain ⟨o, own, rfl⟩ := List.mem_map.mp mem
  exact room.store o.1 o.2 (fit o own)

/-- The code is mapped at every point of a routine's work. -/
theorem Linked.work (h : Linked p base) (ses : Session p H lib S base fs)
    (work : HeapWork H S base m mine k) : Linked p m :=
  h.keeps work.keeps fun _ mem => List.mem_singleton.mp mem ▸ ses.write

end BtcLean.Impl.ISA.X86.Witness
