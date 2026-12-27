import BtcLean.Impl.ISA.RV64.Parse.HashTx
import BtcLean.Impl.ISA.X86.Parse.HashCompact
import BtcLean.Impl.ISA.X86.Parse.ReaderFrame

/-!
  # The state of Core's transaction hashes on x86-64

  `SerializeTransaction` gives the pieces of a transaction to the hasher one
  after the other.

  Checked claims:
  * `Hashing.write`: a call of `CSHA256::Write` appends one piece.
  * `Hashing.compact`: a call of `WriteCompactSize` appends one length.
-/

namespace BtcLean.Impl.ISA.X86.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.RV64.Chain (Spells buffered_across changes_copy changes_parts)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Serialize
open Core.Sha (Buffered)
open CoreSha (Service)
open Chain Wide

/-- `SerializeTransaction` is inside its body. The part `left` of the message is
not yet in the hasher `h`. -/
structure Hashing (p : Permissions) (lib : Library) (fs v h : Word) (r : Nat → Word) (l : Word)
    (m : Memory) (message left : List UInt8) (heap : Memory) : Prop where
  /-- The code, the library and the constants. -/
  env : HashEnv p lib fs v heap
  /-- The saved registers. -/
  frame : ReaderFrame r v l heap
  /-- The message so far. -/
  prior : ∃ done, done ++ left = message ∧ Buffered heap h done
  /-- Everything else is unchanged. -/
  changes : Changes [(r 4 - 4312#64, 4312), (h, 104)] m heap

variable {p : Permissions} {lib : Library} {fs v q h l : Word} {m heap out : Memory}
  {r u : Nat → Word} {message input left more : List UInt8} {al n : Nat} {f : Flags}

/-- Stores to the stack change writable bytes only. -/
theorem HashSink.silent (sink : HashSink p r q h 4312 m)
    (changes : Changes [(r 4 - 4312#64, 4320)] heap out) : Frozen (user p) heap out :=
  fun x fixed => by
    refine changes x fun a mem => Nat.not_lt.mp fun hit => fixed ?_
    obtain rfl : a = (r 4 - 4312#64, 4320) := by simpa using mem
    have own := sink.stack.write.2 _ hit
    rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at own

/-- One more piece of the message. The stores are below the saved registers. -/
theorem Hashing.next (s : Hashing p lib fs v h r l m message left heap)
    (sink : HashSink p r q h 4312 m)
    (changes : Changes [(r 4 - 4312#64, 4248), (h, 104)] heap out)
    (keep : Frozen (user p) heap out) (prior : ∃ done, done ++ more = message ∧ Buffered out h done)
    : Hashing p lib fs v h r l m message more out := by
  have ⟨env, frame, _, since⟩ := s
  have ⟨link, df, stack, stream, target, object, one, two, three⟩ := sink
  have two : Apart (r 4 - 4312#64, 4320) (h, 104) := two
  refine ⟨env.frozen keep, frame.copied (changes_copy changes ?_), prior,
    since.trans (changes_parts changes (by simpa using ⟨.inl (by region), .inr .refl⟩))⟩
  simpa using ⟨by region, by region⟩

/-- Stores to the locals. -/
theorem Hashing.stores (s : Hashing p lib fs v h r l m message left heap)
    (sink : HashSink p r q h 4312 m) (changes : Changes [(r 4 - 4312#64, 4248)] heap out) :
    Hashing p lib fs v h r l m message left out := by
  obtain ⟨done, all, prior⟩ := s.prior
  have two : Apart (r 4 - 4312#64, 4320) (h, 104) := sink.two
  exact s.next sink (changes.mono (by simp))
    (sink.silent (changes_parts changes (by simpa using (by region :
      Part (r 4 - 4312#64, 4248) (r 4 - 4312#64, 4320)))))
    ⟨done, all, buffered_across prior changes (by region)⟩

/-- The call has returned, and `left` is what is left to hash. The locals of the
function keep their values. -/
def Hashed (p : Permissions) (lib : Library) (fs v h : Word) (r : Nat → Word) (l : Word)
    (m : Memory) (message left : List UInt8) (u : Nat → Word) (heap : Memory) (t : State) : Prop :=
  t.pc = readLE heap (u 4) 8 ∧ t.fsBase = fs ∧ t.regs 4 = r 4 - 136#64 ∧
    Keeps [3, 5, 12, 13, 14, 15] t.regs u ∧ Forward t.regs ∧
    Hashing p lib fs v h r l m message left t.mem ∧ Frozen (user p) heap t.mem ∧
    Copy heap t.mem (r 4 - 136#64) (r 4 - 136#64) 72

/-- `CSHA256::Write`. -/
theorem Hashing.write (sink : HashSink p r q h 4312 m) (short : message.length < 2 ^ 63)
    (s : Hashing p lib fs v h r l m message (input ++ left) heap)
    (link : Canonical (readLE heap (u 4) 8)) (df : Forward u) (u4 : u 4 = r 4 - 144#64)
    (u7 : u 7 = h) (u2 : u 2 = BitVec.ofNat 64 n) (length : input.length = n)
    (text : Spells (u 6) input heap) (src : Shown (reads p) al (u 6, n))
    (one : Apart (r 4 - 4312#64, 4176) (u 6, n)) (two : Apart (h, 104) (u 6, n)) :
    Leads p lib ⟨Service.write.base, u, f, heap, fs⟩
      (Hashed p lib fs v h r l m message left u heap) := by
  have ⟨link', df', stack, stream, target, object, one', two', three⟩ := sink
  have stack : Owned (reads p) (writes p) 16 (r 4 - 4312#64, 4320) := stack
  have two' : Apart (r 4 - 4312#64, 4320) (h, 104) := two'
  obtain ⟨done, all, prior⟩ := s.prior
  have env := s.env
  have total := congrArg List.length all
  simp only [List.length_append, length] at total
  have place : HasherSite p u heap := by
    refine ⟨link, df, ?_, ?_, by rwa [u7], ?_⟩
    · rw [u4]
      x_side
    · rw [u4]
      x_side
    · rw [u4, u7]
      region
  have call := leads_hasherWrite (fs := fs) (f := f) env.hash.cover env.hash.hasher place
    (by rwa [u7]) text length u2 (by omega) src (by rw [u4]; exact one.mono (by region))
    (by rwa [u7])
  refine (call.frozen env.host.keep).bind fun t ⟨done', frozen⟩ => .done ?_
  obtain ⟨pcv, top, kept, tls, dir, changes, next, _⟩ := done'
  obtain ⟨pc, w, fl, out, fs'⟩ := t
  dsimp only at top pcv kept tls dir changes next frozen
  rw [u4, u7] at changes
  rw [u7] at next
  refine ⟨pcv, tls, ?_, ?_, dir, ?_, frozen,
    changes_copy changes (by simpa using ⟨by region, by region⟩)⟩
  · dsimp only
    rw [top, u4]
    x_fact
  · exact fun j mem => kept j mem
  · exact s.next sink (changes_parts changes (by simpa using ⟨.inl (by region), .inr .refl⟩))
      frozen ⟨done ++ input, by rw [List.append_assoc]; exact all, next⟩

/-- `WriteCompactSize`. -/
theorem Hashing.compact (sink : HashSink p r q h 4312 m) (short : message.length < 2 ^ 63)
    (s : Hashing p lib fs v h r l m message (CompactSize.encode (UInt64.ofNat n) ++ left) heap)
    (link : Canonical (readLE heap (u 4) 8)) (df : Forward u) (u4 : u 4 = r 4 - 144#64)
    (u7 : u 7 = q) (u6 : u 6 = BitVec.ofNat 64 n) (small : n < 2 ^ 32) :
    Leads p lib ⟨coreAMD64WriteCompactBase, u, f, heap, fs⟩
      (Hashed p lib fs v h r l m message left u heap) := by
  have ⟨link', df', stack, stream, target, object, one', two', three⟩ := sink
  have stack : Owned (reads p) (writes p) 16 (r 4 - 4312#64, 4320) := stack
  have one' : Apart (r 4 - 4312#64, 4320) (q + 8#64, 8) := one'
  have two' : Apart (r 4 - 4312#64, 4320) (h, 104) := two'
  obtain ⟨done, all, prior⟩ := s.prior
  have env := s.env
  have total := congrArg List.length all
  simp only [List.length_append] at total
  have changed := s.changes
  have place : HashSink p u (u 7) h 4168 heap := by
    refine ⟨link, df, ?_, ?_, ?_, object, ?_, ?_, ?_⟩
    · change Owned (reads p) (writes p) 16 (u 4 - 4168#64, 4176)
      rw [u4]
      x_side
    · rwa [u7]
    · rw [u7]
      x_fact
    · change Apart (u 4 - 4168#64, 4176) (u 7 + 8#64, 8)
      rw [u4, u7]
      region
    · change Apart (u 4 - 4168#64, 4176) (h, 104)
      rw [u4]
      region
    · rwa [u7]
  have call := leads_writeCompact (fs := fs) (f := f) env place prior u6 small (by omega)
  refine (call.frozen env.host.keep).bind fun t ⟨done', frozen⟩ => .done ?_
  obtain ⟨pcv, top, kept, tls, dir, changes, next⟩ := done'
  obtain ⟨pc, w, fl, out, fs'⟩ := t
  dsimp only at top pcv kept tls dir changes next frozen
  rw [u4] at changes
  refine ⟨pcv, tls, ?_, ?_, dir, ?_, frozen,
    changes_copy changes (by simpa using ⟨by region, by region⟩)⟩
  · dsimp only
    rw [top, u4]
    x_fact
  · exact fun j mem => kept j mem
  · exact s.next sink (changes_parts changes (by simpa using ⟨.inl (by region), .inr .refl⟩))
      frozen ⟨done ++ _, by rw [List.append_assoc]; exact all, next⟩

end BtcLean.Impl.ISA.X86.Parse
