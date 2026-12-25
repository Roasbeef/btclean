import BtcLean.Impl.ISA.X86.CoreIsOpSuccess
import BtcLean.Impl.ISA.X86.WitnessCode

/-!
  # The code that the tapscript scan calls on x86-64

  The scan of ExecuteWitnessScript calls GetScriptOp and IsOpSuccess. Both
  must be mapped and executable at the entry. No executable byte is
  writable, and the allocator hands out only writable bytes, so both stay
  mapped through the storage calls before the scan.

  Checked claims:
  * The two functions stay mapped at every point of the work.
-/

namespace BtcLean.Impl.ISA.X86.CoreTapscript

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig (Session)

/-- The functions that the scan calls are mapped. -/
structure TapLinked (p : Permissions) (m : Memory) : Prop where
  /-- The reader. -/
  reader : CheckSig.Linked p m
  /-- The test for OP_SUCCESS. -/
  test : TestLinked p m

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base m heap : Memory} {fs : Word} {mine rs : List (Word × Nat)} {k : Nat}

/-- Storage calls and stores to writable ranges preserve the test. -/
theorem TestLinked.keeps (h : TestLinked p m) (keep : H.Keeps rs m heap)
    (own : ∀ r ∈ rs, UserSpan p.writable r.1 r.2) : TestLinked p heap :=
  ⟨keep.mapped (fun i lt => by
    by_contra free
    exact p.protectedCode _ (h.2.2 i lt).2 (H.usable _ _ free).2.2)
    (fun r mem => (own r mem).apart h.2) h.1, h.2⟩

/-- The functions are mapped at every point of a routine's work. -/
theorem TapLinked.work (h : TapLinked p base) (ses : Session p H lib S base fs)
    (work : HeapWork H S base m mine k) : TapLinked p m :=
  ⟨h.reader.keeps work.keeps fun _ mem => List.mem_singleton.mp mem ▸ ses.write,
    h.test.keeps work.keeps fun _ mem => List.mem_singleton.mp mem ▸ ses.write⟩

end BtcLean.Impl.ISA.X86.CoreTapscript
