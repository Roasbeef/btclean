import BtcLean.Impl.ISA.X86.HashHost
import BtcLean.Impl.ISA.X86.HashSum

/-!
  # The Go runtime runs btcd's hash functions on x86-64

  The spend theorems use a library that answers the calls of the hash functions, and the
  runtime answers all other calls. This module replaces the first library by the linked code of
  the hash functions, so that only the runtime is left.

  Checked claims:
  * From every legal call of a hash function the linked code, with the runtime, returns a legal
    reply.
  * A run with both libraries is also a run with the runtime alone, if the code of the hash
    functions is loaded at its start. The runtime then answers no call of a hash function.
-/

namespace BtcLean.Impl.ISA.X86.HashMachine

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Frozen)
open Wide

variable {p q : Permissions} {H : GoHeap} {lib : Library} {g : Word} {s t : State}
  {m heap : Memory} {post : State → Prop}

/-- Every legal call runs to a legal reply. -/
theorem leads_hashing (host : HashHost p q H g lib) (prog : HashProgram q s.fsBase g s.mem)
    (df : Forward s.regs) (ask : HashAsked p H s) : Leads p lib s (HashReplied p H s) := by
  have code := prog.within host.loose
  have own {depth top : Nat} {I : Word → Prop} {start : Memory}
      (f : GoFrame p H ⟨s.regs 4, depth, top⟩ (s.regs 14) I start s.mem) : g = s.regs 14 :=
    (host.routine _ (f.mark host.marks).2.2.2).symm
  cases ask with
  | write enter sink fits size room legal source clear deep =>
    exact leads_write host.user (own enter.frame ▸ code) host.marks host.low df enter sink fits
      size room legal source clear deep
  | sum enter sink fits nil room deep =>
    exact leads_sum host.user (own enter.frame ▸ prog) host.loose host.grants host.grows
      host.marks host.low df enter sink fits nil room deep
  | single entry slots zero canonical frame fits size room legal source deep =>
    exact leads_single host.user (own frame ▸ code) host.marks host.low df entry slots zero
      canonical frame fits size room legal source deep

/-- The bytes that neither the program nor the runtime writes. -/
theorem frozen_kept (host : HashHost p q H g lib)
    (kept : ∀ x, ¬p.writable x → ¬H.records x → heap x = m x) : Frozen (user q) m heap :=
  fun x no => kept x (fun write => no ((host.grants x).mpr (.inl write)))
    fun mine => no ((host.grants x).mpr (.inr mine))

/-- The code of the hash functions replaces the library with their contracts. At the end the
thread base and the direction flag are the same as at the start. -/
theorem implement (run : Leads p (Library.patch HashEntry (hashing p H) lib) s post)
    (host : HashHost p q H g lib) (prog : HashProgram q s.fsBase g s.mem)
    (df : Forward s.regs) : Leads p (lib.only fun s => ¬HashEntry s) s
      fun t => post t ∧ t.fsBase = s.fsBase ∧ t.regs 48 = s.regs 48 := by
  let out (t : State) : Prop := post t ∧ t.fsBase = s.fsBase ∧ t.regs 48 = s.regs 48
  have all : Frozen (user q) s.mem s.mem → s.fsBase = s.fsBase → s.regs 48 = s.regs 48 →
      Leads p (lib.only fun s => ¬HashEntry s) s out := by
    refine run (fun t => Frozen (user q) s.mem t.mem → t.fsBase = s.fsBase →
        t.regs 48 = s.regs 48 → Leads p (lib.only fun s => ¬HashEntry s) t out)
      (fun _ h _ base turn => .done ⟨h, base, turn⟩)
      (fun _ _ path next same base turn => Served.code path (next
        (same.trans fun x no => Trace.frozen path x fun write =>
          no (writes_looser host.loose write))
        ((Trace.base path).trans base) ((Trace.direction path).trans turn)))
      fun t ready reply next same base turn => ?_
    rcases ready with ⟨one, ask⟩ | ⟨out, ready⟩
    · refine (leads_hashing host.only (base ▸ prog.frozen same)
        (by unfold Forward; rw [turn]; exact df) ask).bind fun v done => ?_
      exact next v ⟨fun _ => done, fun no => absurd one no⟩
        (same.trans (frozen_kept host done.fixed)) (done.still.1.trans base)
        (done.still.2.trans turn)
    · obtain ⟨u, some'⟩ := reply
      refine .call ⟨ready, out⟩ ⟨u, some'.2 out⟩ fun v done => ?_
      have still := host.still t v ready done
      exact next v ⟨fun one => absurd one out, fun _ => done⟩
        (same.trans (frozen_kept host (host.kept t v ready done))) (still.1.trans base)
        (still.2.trans turn)
  exact all .refl rfl rfl

end BtcLean.Impl.ISA.X86.HashMachine
