import BtcLean.Impl.ISA.LibraryPatch
import BtcLean.Impl.ISA.Symbolic.Regions
import BtcLean.Impl.ISA.X86.Wide.Thread

/-!
  # Services with proved code on the wide x86-64 machine

  A run uses a library with contracts for some functions. If the code of a
  function is in memory and a proof shows its contract, the run no longer needs
  the contract. The code stays in memory because the program and the library
  change only writable bytes.

  Checked claims:
  * `Leads.implement`: a run with a library is a run with another library if
    every service of the first one is a run with the second one, from every
    memory with the same constant bytes and the same thread base.
  * Changes of writable ranges leave the constant bytes alone.
-/

namespace BtcLean.Impl.ISA.X86.Wide

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.Wide (Frozen)

variable {p : Permissions} {lib base part : Library} {post : State → Prop} {s : State}
  {m heap : Memory} {rs : List (Word × Nat)}

/-- The replies of the library change only bytes that the program may write. -/
def Contained (p : Permissions) (lib : Library) : Prop :=
  ∀ s t, lib.ready s → lib.reply s t → Frozen (user p) s.mem t.mem

/-- Replace the services of a library by their code. -/
theorem Leads.implement (run : Leads p lib s post) (keep : Contained p lib) (steady : Steady lib)
    (code : ∀ t, lib.ready t → Frozen (user p) s.mem t.mem → t.fsBase = s.fsBase →
      Leads p base t (lib.reply t)) : Leads p base s post := by
  have all : Frozen (user p) s.mem s.mem → s.fsBase = s.fsBase → Leads p base s post :=
    run (fun t => Frozen (user p) s.mem t.mem → t.fsBase = s.fsBase → Leads p base t post)
      (fun _ h _ _ => .done h)
      (fun _ _ path next same tls => Served.code path
        (next (same.trans (Trace.frozen path)) ((Trace.base path).trans tls)))
      fun t ready _ next same tls => (code t ready same tls).bind fun u reply =>
        next u reply (same.trans (keep t u ready reply)) ((steady t u ready reply).trans tls)
  exact all .refl rfl

/-- Changes of writable ranges. -/
theorem frozen_changes (h : Changes rs m heap) (own : ∀ r ∈ rs, Span (writes p) r.1 r.2) :
    Frozen (user p) m heap := fun x fixed =>
  h x (outside_iff.mpr fun r mem hit => fixed (by
    have at_ : r.1 + BitVec.ofNat 64 (x - r.1).toNat = x := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
    exact at_ ▸ (own r mem).2 _ hit))

/-- The combined library is contained if both parts are. -/
theorem Contained.patch {here : State → Prop} (one : Contained p part) (two : Contained p base) :
    Contained p (Library.patch here part base) := by
  rintro s t (⟨in_, ready⟩ | ⟨out, ready⟩) reply
  · exact one s t ready (reply.1 in_)
  · exact two s t ready (reply.2 out)

/-- The combined library keeps the thread base if both parts do. -/
theorem steady_patch {here : State → Prop} (one : Steady part) (two : Steady base) :
    Steady (Library.patch here part base) := by
  rintro s t (⟨in_, ready⟩ | ⟨out, ready⟩) reply
  · exact one s t ready (reply.1 in_)
  · exact two s t ready (reply.2 out)

end BtcLean.Impl.ISA.X86.Wide
