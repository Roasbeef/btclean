import BtcLean.Impl.ISA.RV64.Parse.HashCompact
import BtcLean.Impl.ISA.RV64.Parse.Hashing

/-!
  # One more piece of a hashed transaction in Core on RV64

  Checked claims:
  * `Hashing.write`: a call of `CSHA256::Write` hashes the next bytes.
  * `Hashing.compact`: a call of `WriteCompactSize` hashes the next length.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Serialize
open Core.Sha (Buffered)
open CoreSha (Service)
open Chain Wide

variable {p : Permissions} {lib : Library} {cell h : Word} {m heap : Memory}
  {r u : Nat → Word} {message input left : List UInt8} {al n : Nat}

/-- The call has returned, and `left` is what is left to hash. -/
def Hashed (p : Permissions) (lib : Library) (cell h : Word) (r : Nat → Word) (m : Memory)
    (message left : List UInt8) (u : Nat → Word) (heap : Memory) (t : State) : Prop :=
  t.pc = u 1 ∧ Keeps [2, 3, 4, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27] t.regs u ∧
    Hashing p lib cell h r m message left t.mem ∧ Frozen p heap t.mem ∧
    Copy heap t.mem (r 2 - 160#64) (r 2 - 160#64) 56

/-- `CSHA256::Write`. -/
theorem Hashing.write (sink : HashSink p r (r 11) h 4320 m) (short : message.length < 2 ^ 63)
    (s : Hashing p lib cell h r m message (input ++ left) heap) (link : (u 1).toNat % 2 = 0)
    (u2 : u 2 = r 2 - 160#64) (u10 : u 10 = h) (u12 : u 12 = BitVec.ofNat 64 n)
    (length : input.length = n) (text : Spells (u 11) input heap)
    (src : Shown p.readable al (u 11, n))
    (one : Apart (r 2 - 4320#64, 4160) (u 11, n)) (two : Apart (h, 104) (u 11, n)) :
    Leads p lib ⟨Service.write.base, u, heap⟩
      (Hashed p lib cell h r m message left u heap) := by
  have ⟨link', stack, stream, target, object, one', two', three⟩ := sink
  obtain ⟨done, all, prior⟩ := s.prior
  have env := s.env
  have total := congrArg List.length all
  simp only [List.length_append, length] at total
  have place : HasherSite p u := by
    refine ⟨link, ?_, by rwa [u10], ?_⟩
    · rw [u2]
      rv_side
    · rw [u2, u10]
      region
  have call := leads_hasherWrite env.cover env.hasher place (by rwa [u10]) text length u12
    (by omega) src (by rw [u2]; exact one.mono (by region)) (by rwa [u10])
  refine (call.frozen env.host.keep).bind fun t ⟨done', frozen⟩ => .done ?_
  obtain ⟨⟨at_, top, kept⟩, changes, next, _⟩ := done'
  obtain ⟨pc, q, out⟩ := t
  dsimp only at at_ top kept changes next frozen
  rw [u2, u10] at changes
  rw [u10] at next
  refine ⟨at_, ?_, ?_, frozen, changes_copy changes (by simpa using ⟨by region, by region⟩)⟩
  · change Keeps [3, 4, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27] q u at kept
    dsimp only
    rv_keeps
  · refine s.next sink (changes_parts changes (by simpa using ⟨.inl (by region), .inr .refl⟩))
      frozen ⟨done ++ input, by rw [List.append_assoc]; exact all, next⟩

set_option maxRecDepth 65536 in
/-- `WriteCompactSize`. -/
theorem Hashing.compact (sink : HashSink p r (r 11) h 4320 m) (short : message.length < 2 ^ 63)
    (s : Hashing p lib cell h r m message (CompactSize.encode (UInt64.ofNat n) ++ left) heap)
    (link : (u 1).toNat % 2 = 0) (u2 : u 2 = r 2 - 160#64) (u10 : u 10 = r 11)
    (u11 : u 11 = BitVec.ofNat 64 n) (small : n < 2 ^ 32) :
    Leads p lib ⟨coreRV64WriteCompactBase, u, heap⟩
      (Hashed p lib cell h r m message left u heap) := by
  have ⟨link', stack, stream, target, object, one', two', three⟩ := sink
  obtain ⟨done, all, prior⟩ := s.prior
  have env := s.env
  have total := congrArg List.length all
  simp only [List.length_append] at total
  have changed := s.changes
  have place : HashSink p u (u 10) h 4160 heap := by
    refine ⟨link, ?_, ?_, ?_, object, ?_, ?_, ?_⟩
    · rw [u2]
      rv_side
    · rwa [u10]
    · rw [u10]
      rv_fact
    · rw [u2, u10]
      region
    · rw [u2]
      region
    · rwa [u10]
  have call := leads_writeCompact env place prior u11 small (by omega)
  refine (call.frozen env.host.keep).bind fun t ⟨done', frozen⟩ => .done ?_
  obtain ⟨⟨at_, top, kept⟩, changes, next⟩ := done'
  obtain ⟨pc, q, out⟩ := t
  dsimp only at at_ top kept changes next frozen
  rw [u2] at changes
  refine ⟨at_, ?_, ?_, frozen, changes_copy changes (by simpa using ⟨by region, by region⟩)⟩
  · change Keeps [3, 4, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27] q u at kept
    dsimp only
    rv_keeps
  · refine s.next sink (changes_parts changes (by simpa using ⟨.inl (by region), .inr .refl⟩))
      frozen ⟨done ++ _, by rw [List.append_assoc]; exact all, next⟩

end BtcLean.Impl.ISA.RV64.Parse
