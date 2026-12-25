import BtcLean.Impl.ISA.CoreThrowImages
import BtcLean.Impl.ISA.X86.Session

/-!
  # The code behind an exception of x86-64 Core

  Besides the constructor of `CScriptNum` and EvalScript an exception passes
  through the cold part of EvalScript and two functions of `std::string`.

  Checked claims:
  * This code stays mapped while the interpreter works.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig (Session)

/-- The functions that only an exception reaches. -/
inductive ThrowCode where
  /-- The cold part of EvalScript. -/
  | cold
  /-- The constructor of a std::string from a C string. -/
  | text
  /-- The release of the storage of a std::string. -/
  | dispose

/-- The linked address. -/
def ThrowCode.base : ThrowCode → Word
  | .cold => coreAMD64EvalColdBase
  | .text => coreAMD64StringNewBase
  | .dispose => coreAMD64StringDisposeBase

/-- The linked bytes. -/
def ThrowCode.image : ThrowCode → Array (BitVec 8)
  | .cold => coreAMD64EvalCold
  | .text => coreAMD64StringNew
  | .dispose => coreAMD64StringDispose

/-- These functions are mapped and executable. -/
def ThrowLinked (p : Permissions) (m : Memory) : Prop :=
  ∀ k : ThrowCode, Mapped k.base k.image m ∧ UserSpan p.executable k.base k.image.size

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base m heap : Memory} {fs : Word} {mine rs : List (Word × Nat)} {k : Nat}

/-- Storage calls and stores to writable ranges preserve the code. -/
theorem ThrowLinked.keeps (h : ThrowLinked p m) (keep : H.Keeps rs m heap)
    (own : ∀ r ∈ rs, UserSpan p.writable r.1 r.2) : ThrowLinked p heap := fun k =>
  ⟨keep.mapped (fun i lt => by
    by_contra free
    exact p.protectedCode _ ((h k).2.2 i lt).2 (H.usable _ _ free).2.2)
    (fun r mem => (own r mem).apart (h k).2) (h k).1, (h k).2⟩

/-- The code is mapped at every point of a handler's work. -/
theorem ThrowLinked.work (h : ThrowLinked p base) (ses : Session p H lib S base fs)
    (work : HeapWork H S base m mine k) : ThrowLinked p m :=
  h.keeps work.keeps fun _ mem => List.mem_singleton.mp mem ▸ ses.write

end BtcLean.Impl.ISA.X86.Interpreter
