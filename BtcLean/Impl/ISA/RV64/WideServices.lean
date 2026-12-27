import BtcLean.Impl.ISA.LibraryPatch
import BtcLean.Impl.ISA.Symbolic.Regions
import BtcLean.Impl.ISA.RV64.WideBlock

/-!
  # Services with proved code on the wide RV64 machine

  A run uses a library with contracts for some functions. If the code of a
  function is in memory and a proof shows its contract, the run no longer needs
  the contract. The code stays in memory because the program and the library
  change only writable bytes.

  Checked claims:
  * `Leads.implement`: a run with a library is a run with another library if
    every service of the first one is a run with the second one, from every
    memory with the same constant bytes.
  * Changes of writable ranges leave the constant bytes alone.
-/

namespace BtcLean.Impl.ISA.RV64.Wide

open BtcLean.Impl.Btcd.RiscV (Word Memory State)

variable {p : Permissions} {lib base part : Library} {post : State → Prop} {s : State}
  {m heap : Memory} {rs : List (Word × Nat)}

/-- The replies of the library change only bytes that the program may write. -/
def Contained (p : Permissions) (lib : Library) : Prop :=
  ∀ s t, lib.ready s → lib.reply s t → Frozen p s.mem t.mem

/-- Replace the services of a library by their code. -/
theorem Leads.implement (run : Leads p lib s post) (keep : Contained p lib)
    (code : ∀ t, lib.ready t → Frozen p s.mem t.mem → Leads p base t (lib.reply t)) :
    Leads p base s post := by
  have all : Frozen p s.mem s.mem → Leads p base s post :=
    run (fun t => Frozen p s.mem t.mem → Leads p base t post) (fun _ h _ => .done h)
      (fun _ _ path next same => Served.code path (next (same.trans (Trace.frozen path))))
      fun t ready _ next same => (code t ready same).bind fun u reply =>
        next u reply (same.trans (keep t u ready reply))
  exact all .refl

/-- Changes of writable ranges. -/
theorem Frozen.changes (h : Changes rs m heap) (own : ∀ r ∈ rs, Span p.writable r.1 r.2) :
    Frozen p m heap := fun x fixed =>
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

end BtcLean.Impl.ISA.RV64.Wide
