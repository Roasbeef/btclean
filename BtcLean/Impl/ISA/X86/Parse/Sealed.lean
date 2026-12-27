import BtcLean.Impl.ISA.RV64.Parse.Shut
import BtcLean.Impl.ISA.X86.Chain.SealedRun
import BtcLean.Impl.ISA.X86.Parse.HashEnv

/-!
  # Runs that leave finished objects alone on x86-64

  The hash functions only read the transaction. Their theorems ask for bytes
  that the program never writes. A finished object in the heap meets them under
  smaller permissions, and a run with smaller permissions is also a run with the
  larger ones.

  Checked claims:
  * `Leads.unseal`: a run under smaller permissions is a run under larger ones.
  * `HashEnv.seal`: the environment of the hash functions allows the smaller
    permissions.
  * `user_shut`: sealed bytes and canonical addresses restrict the permissions
    in either order.
-/

namespace BtcLean.Impl.ISA.X86.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.Chain (Within changes_frozen)
open BtcLean.Impl.ISA.RV64.Wide (Frozen)
open BtcLean.Impl.ISA.RV64.Parse (GuardIs shut)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSha (Entry Source)
open Chain Wide

variable {p : Permissions} {set : Word → Prop} {lib : Library} {fs v : Word} {m : Memory}
  {s : State} {post : State → Prop}

/-- Sealing and the restriction to canonical addresses commute. -/
theorem user_shut : user (shut p set) = shut (user p) set := by
  have write : writes (shut p set) = fun a => writes p a ∧ ¬set a :=
    funext fun _ => propext and_assoc.symm
  simp only [user, shut] at write ⊢
  congr 1

/-- Sealing takes rights away. -/
theorem shut_within : Within (shut p set) p :=
  ⟨fun _ some => some, fun _ some => some, fun _ some => some.1⟩

/-- The calls whose replies keep the sealed bytes. -/
def sealed (p : Permissions) (set : Word → Prop) (lib : Library) : Library where
  ready s := lib.ready s ∧ ∀ t, lib.reply s t → Frozen (user (shut p set)) s.mem t.mem
  reply := lib.reply

/-- A run under smaller permissions is a run under larger ones. -/
theorem Leads.unseal (h : Leads (shut p set) (sealed p set lib) s post) : Leads p lib s post :=
  h (fun s => Leads p lib s post) (fun _ => .done)
    (fun _ _ path => Served.code (Relation.ReflTransGen.mono
      (fun _ _ => Chain.step_within shut_within) _ _ path))
    fun _ ready some => .call ready.1 some

/-- Fewer writable bytes, for ranges of user addresses. -/
private theorem open_span {a : Word} {n : Nat} (h : UserSpan (shut p set).writable a n) :
    UserSpan p.writable a n :=
  ⟨h.1, fun i lt => ⟨(h.2 i lt).1, (h.2 i lt).2.1⟩⟩

/-- The hasher admits the same calls. -/
private theorem sha_open (h : (CoreSha.library (shut p set)).ready s) :
    (CoreSha.library p).ready s := by
  obtain ⟨k, entry, needs⟩ := h
  refine ⟨k, ⟨entry.pc, entry.text, entry.aligned, entry.link, entry.direction,
    ⟨entry.scratch.1, open_span entry.scratch.2⟩,
    ⟨entry.receiver.1, open_span entry.receiver.2.1, entry.receiver.2.2⟩⟩, ?_⟩
  cases k with
  | construct | reset | count => trivial
  | write => exact needs
  | output => exact needs
  | finalize => exact ⟨open_span needs.1, needs.2⟩

/-- The sealed library leaves the sealed bytes alone. -/
private theorem sha_keeps (cover : lib.Covers (CoreSha.library p))
    (ready : (CoreSha.library (shut p set)).ready s) (t : State) (reply : lib.reply s t) :
    Frozen (user (shut p set)) s.mem t.mem := by
  have allowed := (cover s (sha_open ready)).2.2 t reply
  obtain ⟨k, entry, needs⟩ := ready
  refine changes_frozen (allowed.2 k entry.pc).1 ?_
  have stack : Span (writes (shut p set)) (s.regs 4 - 4096) 4096 := entry.scratch.2
  have receiver : Span (writes (shut p set)) (s.regs 7) 104 := entry.receiver.2.1
  cases k with
  | construct | reset | count | write | output =>
    simpa [CoreSha.Service.writes] using ⟨stack, receiver⟩
  | finalize =>
    have result : Span (writes (shut p set)) (s.regs 6) 32 := needs.1
    simpa [CoreSha.Service.writes] using ⟨stack, receiver, result⟩

/-- `memcpy`, `memmove` and `memset` under the smaller permissions. -/
private theorem bytes_sealed (cover : lib.Covers (byteLibrary p)) :
    (sealed p set lib).Covers (byteLibrary (shut p set)) := by
  have weak (x : Word) (h : writes (shut p set) x) : writes p x := ⟨h.1, h.2.1⟩
  have wide {a : Word} {n : Nat} (h : Span (writes (shut p set)) a n) : Span (writes p) a n :=
    ⟨h.1, fun i lt => weak _ (h.2 i lt)⟩
  have open_ (s : State) (ready : (byteLibrary (shut p set)).ready s) :
      (byteLibrary p).ready s := by
    obtain ⟨⟨one, two, three, four, five⟩, target, which⟩ := ready
    exact ⟨⟨one, two, three, four, wide five⟩, ⟨wide target.1, target.2⟩, which⟩
  intro s ready
  obtain ⟨yes, live, allowed⟩ := cover s (open_ s ready)
  refine ⟨⟨yes, fun t reply => ?_⟩, live, allowed⟩
  have reply := allowed t reply
  obtain ⟨⟨_, _, _, _, stack⟩, target, which⟩ := ready
  have changes : Changes [(s.regs 7, (s.regs 2).toNat), scratch s] s.mem t.mem := by
    rcases which with ⟨at_, _⟩ | ⟨at_, _⟩ | at_
    · exact (reply.2.1 (.inl at_)).1
    · exact (reply.2.1 (.inr at_)).1
    · exact (reply.2.2 at_).1
  exact changes_frozen changes (List.forall_mem_cons.mpr
    ⟨target.1, List.forall_mem_singleton.mpr stack⟩)

/-- The environment of the hash functions allows the smaller permissions. -/
theorem HashEnv.seal (h : HashEnv p lib fs v m) (set : Word → Prop) :
    HashEnv (shut p set) (sealed p set lib) fs v m := by
  have ⟨host, known, hash, code⟩ := h
  have bytes := host.bytes
  refine ⟨⟨host.guard, fun x hit own => host.guardFixed x hit ⟨own.1, own.2.1⟩,
    fun _ _ ready reply => ready.2 _ reply, bytes_sealed bytes, host.null⟩,
    ⟨fun x hit own => known.fixed x hit ⟨own.1, own.2.1⟩, known.value⟩,
    ⟨fun s ready => ?_, hash.hasher, hash.lengths⟩, code⟩
  obtain ⟨yes, live, allowed⟩ := hash.cover s (sha_open ready)
  exact ⟨⟨yes, fun t reply => sha_keeps hash.cover ready t reply⟩, live, allowed⟩

end BtcLean.Impl.ISA.X86.Parse
