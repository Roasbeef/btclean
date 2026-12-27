import BtcLean.Impl.ISA.RV64.Parse.HashEnv
import BtcLean.Impl.ISA.RV64.Parse.Tighter

/-!
  # Runs that leave finished objects alone on RV64

  The hash functions only read the transaction. Their theorems ask for bytes
  that the program never writes. A finished object in the heap meets them under
  smaller permissions, and a run with smaller permissions is also a run with the
  larger ones.

  Checked claims:
  * `step_open`: a step under smaller permissions is a step under larger ones.
  * `Leads.unseal`: so is a run, and its calls are calls of the same library.
  * `HashEnv.seal`: the environment of the hash functions allows the smaller
    permissions.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open CoreSha (Service)
open Chain Wide

variable {p : Permissions} {set : Word → Prop} {lib : Library} {cell : Word} {m : Memory}
  {s t : State} {post : State → Prop} {a : Word} {n : Nat}

/-- Fewer writable bytes, for ranges. -/
theorem span_open (h : Span (shut p set).writable a n) : Span p.writable a n :=
  ⟨h.1, fun i lt => (h.2 i lt).1⟩

/-- Fewer writable bytes, for accesses. -/
theorem access_open (h : DataAccess (shut p set).writable a n) : DataAccess p.writable a n :=
  ⟨h.1, span_open h.2⟩

/-- A step under smaller permissions is a step under larger ones. -/
theorem step_open (h : Step (shut p set) s t) : Step p s t := by
  rcases h with ⟨even, op, n, fetched, span, allowed, done⟩ |
    ⟨even, op, n, fetched, span, allowed, done⟩
  · refine .inl ⟨even, op, n, fetched, span, ?_, done⟩
    cases op <;> first | exact allowed | exact access_open allowed
  · refine .inr ⟨even, op, n, fetched, span, ?_, done⟩
    cases op <;> first | exact allowed | exact access_open allowed |
      exact ⟨allowed.1, access_open allowed.2⟩ |
      exact ⟨allowed.1, allowed.2.1, access_open allowed.2.2⟩

/-- The library for the hash functions while the bytes of `set` are sealed. The
calls have the same replies as before. -/
def sealed (p : Permissions) (set : Word → Prop) (lib : Library) : Library where
  ready s := (CoreSha.library (shut p set)).ready s ∨ (byteLibrary (shut p set)).ready s
  reply := lib.reply

/-- The hasher admits the same calls. -/
theorem sha_open (h : (CoreSha.library (shut p set)).ready s) : (CoreSha.library p).ready s := by
  obtain ⟨k, entry, needs⟩ := h
  refine ⟨k, ⟨entry.pc, entry.text, entry.aligned, entry.link, entry.scratch.1,
    span_open entry.scratch.2⟩, ?_⟩
  have receiver (h : CoreSha.Receiver (shut p set) s) : CoreSha.Receiver p s :=
    ⟨h.1, h.2.1, span_open h.2.2.1, h.2.2.2⟩
  cases k with
  | construct | reset | count => exact receiver needs
  | write => exact ⟨receiver needs.1, needs.2⟩
  | finalize => exact ⟨receiver needs.1, span_open needs.2.1, needs.2.2⟩
  | output => exact ⟨receiver needs.1, needs.2⟩
  | copy => exact ⟨span_open needs.1, needs.2⟩
  | fill => exact ⟨span_open needs.1, needs.2⟩

/-- So do the byte functions. -/
theorem byte_open (h : (byteLibrary (shut p set)).ready s) : (byteLibrary p).ready s := by
  obtain ⟨⟨aligned, link, read, write⟩, call⟩ := h
  refine ⟨⟨aligned, link, read, span_open write⟩, ?_⟩
  rcases call with ⟨at_, ⟨src, dst, one, two⟩, gap⟩ | ⟨at_, dst, gap⟩
  · exact .inl ⟨at_, ⟨src, span_open dst, one, two⟩, gap⟩
  · exact .inr ⟨at_, span_open dst, gap⟩

/-- A run under smaller permissions is a run under larger ones. -/
theorem Leads.unseal (sha : lib.Covers (CoreSha.library p)) (bytes : lib.Covers (byteLibrary p))
    (h : Leads (shut p set) (sealed p set lib) s post) : Leads p lib s post := by
  refine h (Leads p lib · post) (fun s done => .done done) (fun s t path run => ?_)
    fun s ready live run => ?_
  · refine .code ?_ run
    clear run
    induction path with
    | refl => exact .refl
    | tail _ last ih => exact ih.tail (step_open last)
  · refine .call ?_ live run
    rcases ready with ready | ready
    · exact (sha s (sha_open ready)).1
    · exact (bytes s (byte_open ready)).1

/-- Changes of writable ranges change writable bytes only. -/
theorem frozen_of {rs : List (Word × Nat)} {heap : Memory} (changes : Changes rs m heap)
    (own : ∀ r ∈ rs, Span p.writable r.1 r.2) : Frozen p m heap := fun x fixed =>
  changes x fun r mem => Nat.not_lt.mp fun hit => fixed (by
    have := (own r mem).2 _ hit
    rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this)

/-- The sealed library leaves the sealed bytes alone. -/
theorem sealed_keep (sha : lib.Covers (CoreSha.library p)) (bytes : lib.Covers (byteLibrary p))
    (ready : (sealed p set lib).ready s) (reply : lib.reply s t) :
    Frozen (shut p set) s.mem t.mem := by
  rcases ready with ready | ready
  · have ⟨_, all⟩ := (sha s (sha_open ready)).2.2 t reply
    obtain ⟨k, entry, needs⟩ := ready
    refine frozen_of (all k entry.pc).1 ?_
    have stack := entry.scratch.2
    cases k with
    | construct | reset | count => simpa [Service.writes] using ⟨stack, needs.2.2.1⟩
    | write => simpa [Service.writes] using ⟨stack, needs.1.2.2.1⟩
    | output => simpa [Service.writes] using ⟨stack, needs.1.2.2.1⟩
    | finalize => simpa [Service.writes] using ⟨stack, needs.1.2.2.1, needs.2.1⟩
    | copy => simpa [Service.writes] using ⟨stack, needs.1⟩
    | fill => simpa [Service.writes] using ⟨stack, needs.1⟩
  · have ⟨_, copied, filled⟩ := (bytes s (byte_open ready)).2.2 t reply
    obtain ⟨⟨_, _, _, stack⟩, call⟩ := ready
    rcases call with ⟨at_, ⟨_, dst, _, _⟩, _⟩ | ⟨at_, dst, _⟩
    · exact frozen_of (copied at_).1 (by simpa [CoreSpend.heapScratch] using ⟨dst, stack⟩)
    · exact frozen_of (filled at_).1 (by simpa [CoreSpend.heapScratch] using ⟨dst, stack⟩)

/-- The environment of the hash functions allows the smaller permissions. -/
theorem HashEnv.seal (h : HashEnv p lib cell m) (set : Word → Prop) :
    HashEnv (shut p set) (sealed p set lib) cell m := by
  have t : Tighter p (shut p set) := shut_tight
  have ⟨⟨slot, slotFixed, slotValue, guard, guardFixed, _, bytes, null⟩, sha, hasher, lengths,
    code, rows⟩ := h
  refine ⟨⟨slot, fun x hit own => slotFixed x hit own.1, slotValue, guard,
    fun x hit own => guardFixed x hit own.1, fun _ _ => sealed_keep sha bytes, ?_, null⟩, ?_,
    hasher, lengths, code, ?_⟩
  · intro s ready
    have ⟨_, live, same⟩ := bytes s (byte_open ready)
    exact ⟨.inr ready, live, same⟩
  · intro s ready
    have ⟨_, live, same⟩ := sha s (sha_open ready)
    exact ⟨.inl ready, live, same⟩
  · exact ⟨⟨t.given rows.input.given, rows.input.bytes⟩,
      ⟨t.given rows.output.given, rows.output.bytes⟩,
      ⟨t.given rows.item.given, rows.item.bytes⟩⟩

end BtcLean.Impl.ISA.RV64.Parse
