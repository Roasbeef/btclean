import BtcLean.Impl.ISA.RV64.Chain.NarrowScript
import BtcLean.Impl.ISA.X86.Chain.SealedRun

/-!
  # Functions that write to their stack only on x86-64

  The theorems about functions that only read a script ask that no code may
  write the script. A caller may have built the script itself. For the time of
  the call it can give up the right to write anything but the stack of the
  function. A run with fewer rights is also a run with all of them.

  Checked claims:
  * `leads_narrow`: the conclusion of a run in which only the range `S` can be
    written holds in the program.
  * `Host.narrow`: the surroundings are the same with fewer rights.
  * `leads_seen`: in such a run no code writes a script outside of `S`.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.Chain (ScriptAt SeenAt changes_frozen only_within)
open BtcLean.Impl.ISA.RV64.Wide (Frozen)
open BtcLean.Impl.ISA.Symbolic
open Wide

variable {p : Permissions} {lib : Library} {S r : Word × Nat} {fs a : Word} {m : Memory}
  {s : State} {post : State → Prop} {al : Nat} {bytes : List UInt8}

/-- The order of the two restrictions does not matter. -/
theorem user_only : user (p.only S) = (user p).only S := by
  have write : writes (p.only S) = fun a => writes p a ∧ Hits S a :=
    funext fun _ => propext and_assoc.symm
  simp only [user, Permissions.only] at write ⊢
  congr 1

/-- The library as far as it changes only the range `S`. -/
def narrowLibrary (lib : Library) (p : Permissions) (S : Word × Nat) : Library where
  ready s := lib.ready s ∧ ∀ t, lib.reply s t → Frozen (user (p.only S)) s.mem t.mem
  reply := lib.reply

/-- The conclusion of a run that writes only the range `S`. -/
theorem leads_narrow (h : Leads (p.only S) (narrowLibrary lib p S) s post) : Leads p lib s post :=
  h (fun s => Leads p lib s post) (fun _ => .done)
    (fun _ _ path => Served.code (Relation.ReflTransGen.mono
      (fun _ _ => step_within only_within) _ _ path))
    fun _ ready some => .call ready.1 some

private theorem span {P Q : Word → Prop} {a : Word} {n : Nat} (le : ∀ x, P x → Q x)
    (h : Span P a n) : Span Q a n := ⟨h.1, fun i lt => le _ (h.2 i lt)⟩

/-- `memcpy`, `memmove` and `memset` under fewer rights. -/
theorem narrow_bytes (cover : lib.Covers (byteLibrary p)) :
    (narrowLibrary lib p S).Covers (byteLibrary (p.only S)) := by
  have weak (x : Word) (h : writes (p.only S) x) : writes p x := ⟨h.1, h.2.1⟩
  intro s ready
  have ⟨⟨one, two, three, four, stack⟩, target, which⟩ := ready
  obtain ⟨yes, live, allowed⟩ := cover s
    ⟨⟨one, two, three, four, span weak stack⟩, ⟨span weak target.1, target.2⟩, which⟩
  refine ⟨⟨yes, fun t reply => ?_⟩, live, allowed⟩
  replace reply := allowed t reply
  have changes : Changes [(s.regs 7, (s.regs 2).toNat), scratch s] s.mem t.mem := by
    rcases which with ⟨at_, _⟩ | ⟨at_, _⟩ | at_
    · exact (reply.2.1 (.inl at_)).1
    · exact (reply.2.1 (.inr at_)).1
    · exact (reply.2.2 at_).1
  exact changes_frozen changes (List.forall_mem_cons.mpr
    ⟨target.1, List.forall_mem_singleton.mpr stack⟩)

/-- The surroundings with fewer rights. -/
theorem Host.narrow (host : Host p lib fs) : Host (p.only S) (narrowLibrary lib p S) fs where
  guard := host.guard
  guardFixed x hit write := host.guardFixed x hit ⟨write.1, write.2.1⟩
  keep _ t ready reply := ready.2 t reply
  bytes := narrow_bytes host.bytes
  null := host.null

/-- The code is the same. -/
theorem linked_narrow {ι : Type} {images : ι → CodeImage} (code : Linked p images m) :
    Linked (p.only S) images m := fun i => code i

/-- The range `S` is still the stack of the function. -/
theorem owned_narrow (h : Owned (reads p) (writes p) al S) :
    Owned (reads (p.only S)) (writes (p.only S)) al S :=
  ⟨h.toShown, h.write.1, fun i lt =>
    ⟨(h.write.2 i lt).1, (h.write.2 i lt).2, hits_offset lt⟩⟩

/-- A script outside the stack is never written with fewer rights. -/
theorem seen_narrow (h : SeenAt (user p) S a bytes m) : ScriptAt (user (p.only S)) a bytes m := by
  rw [user_only]
  exact h

/-- In a run that writes only the range `S` no code writes a script outside of
`S`. -/
theorem leads_seen {ι : Type} {images : ι → CodeImage} (host : Host p lib fs)
    (code : Linked p images m) (stack : Owned (reads p) (writes p) al S)
    (run : ∀ (q : Permissions) (lib : Library), Host q lib fs → Linked q images m →
      Owned (reads q) (writes q) al S →
      (∀ {al : Nat} {r : Word × Nat}, Shown (reads p) al r → Shown (reads q) al r) →
      (∀ {a : Word} {bytes : List UInt8}, SeenAt (user p) S a bytes m →
        ScriptAt (user q) a bytes m) → Leads q lib s post) :
    Leads p lib s post :=
  leads_narrow (run _ _ host.narrow (linked_narrow code) (owned_narrow stack) id seen_narrow)

end BtcLean.Impl.ISA.X86.Chain
