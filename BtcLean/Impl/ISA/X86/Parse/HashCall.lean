import BtcLean.Impl.ISA.X86.Parse.HashStart

/-!
  # One piece of a transaction hash on x86-64

  Checked claims:
  * `HashBody.write`: a call of `CSHA256::Write` in `SerializeTransaction`
    appends one piece, and the function keeps its registers.
  * `HashBody.compact`: a call of `WriteCompactSize` appends one length.
-/

namespace BtcLean.Impl.ISA.X86.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.RV64.Chain (Spells changes_parts)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Serialize
open CoreSha (Service)
open Chain Wide

variable {p : Permissions} {lib : Library} {fs v q h l back : Word} {m heap m1 : Memory}
  {r u w : Nat → Word} {message input left : List UInt8} {al n : Nat} {f : Flags} {mark : Bool}

/-- The stream still points to the hasher. -/
theorem HashBody.target (s : HashBody p lib fs v h q r l m message left mark u heap)
    (sink : HashSink p r q h 4312 m) : readLE heap (q + 8#64) 8 = h := by
  have changed := s.hashing.changes
  have one : Apart (r 4 - 4312#64, 4320) (q + 8#64, 8) := sink.one
  have three := sink.three
  have target := sink.target
  x_fact

/-- The call of `CSHA256::Write` for one piece. The registers `w` and the
memory `m1` are the ones at the entry of the callee. -/
theorem HashBody.write (s : HashBody p lib fs v h q r l m message (input ++ left) mark u heap)
    (sink : HashSink p r q h 4312 m) (short : message.length < 2 ^ 63)
    (stores : Changes [(r 4 - 4312#64, 4248)] heap m1)
    (flag : readLE m1 (r 4 - 121#64) 1 = if mark then 1#64 else 0#64)
    (link : readLE m1 (w 4) 8 = back) (canonical : Canonical back) (df : Forward w)
    (keeps : ∀ j ∈ [3, 5, 12, 13, 14, 15], w j = u j) (w4 : w 4 = r 4 - 144#64) (w7 : w 7 = h)
    (w2 : w 2 = BitVec.ofNat 64 n) (length : input.length = n) (text : Spells (w 6) input m1)
    (src : Shown (reads p) al (w 6, n)) (one : Apart (r 4 - 4312#64, 4176) (w 6, n))
    (two : Apart (h, 104) (w 6, n)) :
    Leads p lib ⟨Service.write.base, w, f, m1, fs⟩ fun t =>
      t.pc = back ∧ t.fsBase = fs ∧
      HashBody p lib fs v h q r l m message left mark t.regs t.mem ∧
      ∀ j ∈ [3, 5, 12, 13, 14, 15], t.regs j = u j := by
  have s1 := s.hashing.stores sink stores
  refine (Hashing.write sink short s1 (by rw [link]; exact canonical) df w4 w7 w2 length text src
    one two).bind fun t done => .done ?_
  have after := s.after sink stores flag done keeps
  exact ⟨done.1.trans link, done.2.1, after⟩

/-- The call of `WriteCompactSize` for one length. -/
theorem HashBody.compact (s : HashBody p lib fs v h q r l m message
      (CompactSize.encode (UInt64.ofNat n) ++ left) mark u heap)
    (sink : HashSink p r q h 4312 m) (short : message.length < 2 ^ 63)
    (stores : Changes [(r 4 - 4312#64, 4248)] heap m1)
    (flag : readLE m1 (r 4 - 121#64) 1 = if mark then 1#64 else 0#64)
    (link : readLE m1 (w 4) 8 = back) (canonical : Canonical back) (df : Forward w)
    (keeps : ∀ j ∈ [3, 5, 12, 13, 14, 15], w j = u j) (w4 : w 4 = r 4 - 144#64) (w7 : w 7 = q)
    (w6 : w 6 = BitVec.ofNat 64 n) (small : n < 2 ^ 32) :
    Leads p lib ⟨coreAMD64WriteCompactBase, w, f, m1, fs⟩ fun t =>
      t.pc = back ∧ t.fsBase = fs ∧
      HashBody p lib fs v h q r l m message left mark t.regs t.mem ∧
      ∀ j ∈ [3, 5, 12, 13, 14, 15], t.regs j = u j := by
  have s1 := s.hashing.stores sink stores
  refine (Hashing.compact sink short s1 (by rw [link]; exact canonical) df w4 w7 w6 small).bind
    fun t done => .done ?_
  have after := s.after sink stores flag done keeps
  exact ⟨done.1.trans link, done.2.1, after⟩

end BtcLean.Impl.ISA.X86.Parse
