import BtcLean.Impl.ISA.X86.Parse.HashStack

/-!
  # The end of a transaction hash on x86-64

  Checked claims:
  * `lockEnd`: `SerializeTransaction` hashes the lock time, checks its stack
    guard and returns with the whole message in the hasher.
-/

namespace BtcLean.Impl.ISA.X86.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.RV64.Chain (Given spells_number)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Serialize
open Core.Sha (Buffered)
open Chain Wide

variable {p : Permissions} {lib : Library} {fs v q h l : Word} {m heap : Memory}
  {r u : Nat → Word} {message : List UInt8} {f g : Flags} {time : UInt32} {mark : Bool}

set_option maxRecDepth 65536 in
/-- The lock time, and the return. -/
theorem lockEnd (sink : HashSink p r q h 4312 m) (short : message.length < 2 ^ 63)
    (s : HashBody p lib fs v h q r (readLE m (r 4) 8) m message (Codec.encode time) mark u heap)
    (given : Given (user p) 8 (r 7, 56))
    (value : readLE m (r 7 + 52#64) 4 = time.toBitVec.setWidth 64) :
    Leads p lib ⟨coreAMD64HashTxBase + 663#64, u, f, heap, fs⟩
      (Returned saved ⟨coreAMD64HashTxBase, r, g, m, fs⟩ [(r 4 - 4312#64, 4312), (h, 104)]
        fun _ heap => Buffered heap h message) := by
  have ⟨link, df, stack, stream, target, object, one, two, three⟩ := sink
  have stack : Owned (reads p) (writes p) 16 (r 4 - 4312#64, 4320) := stack
  have object : Owned (reads p) (writes p) 8 (h, 104) := object
  have one : Apart (r 4 - 4312#64, 4320) (q + 8#64, 8) := one
  have two : Apart (r 4 - 4312#64, 4320) (h, 104) := two
  have u4 := s.u4
  have u3 := s.u3
  have u12 := s.u12
  have target' := s.target sink
  have ⟨shown, fixed⟩ := given
  have header : Shown (reads p) 8 (r 7, 56) := shown
  have gap : Apart (r 4 - 4312#64, 4320) (r 7, 56) :=
    apart_fixed fixed stack.write Part.refl Part.refl
  have value' : readLE heap (r 7 + 52#64) 4 = time.toBitVec.setWidth 64 :=
    (given.field s.quiet 52 4 (by decide)).trans value
  have code' := s.hashing.env.code .hashTx
  replace s : HashBody p lib fs v h q r (readLE m (r 4) 8) m message (Codec.encode time ++ [])
      mark u heap := by
    rwa [List.append_nil]
  x_run code'
  refine (s.write (al := 4) (n := 4) (back := 8540547#64) sink short (by region) ?flag ?link
    ?canonical ?df ?keeps (by x_fact) (by x_fact) (by x_fact) (encodeBitVecLE_length 4 _) ?text
    ?src ?one ?two).bind fun t done => ?_
  case flag =>
    rw [← s.flag]
    x_fact
  case link => x_fact
  case canonical =>
    unfold Canonical
    decide
  case df => simpa [Forward, put] using s.df
  case keeps =>
    intro j mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [put]
  case text =>
    simp only [↓readPut]
    exact spells_number (by
      x_fact
      bv_decide)
  case src => x_side
  case one => x_side
  case two => x_side
  obtain ⟨pc, w, g2, m2, fs2⟩ := t
  obtain ⟨at_, tls, s, -⟩ := done
  dsimp only at at_ tls s
  subst at_ tls
  have ⟨env, frame, prior, changes⟩ := s.hashing
  have ⟨host, known, _, _⟩ := env
  have ⟨guard, guardFixed, _, _, _⟩ := host
  have ⟨s0, s15, s14, s13, s12, s5, s3, sg⟩ := frame
  have free : Apart (r 4 - 4312#64, 4320) (fs2 + 40#64, 8) :=
    apart_fixed known.fixed stack.write Part.refl Part.refl
  have other : Apart (h, 104) (fs2 + 40#64, 8) :=
    apart_fixed known.fixed object.write Part.refl Part.refl
  have again : readLE m (fs2 + 40#64) 8 = v := by
    have changed := changes
    rw [← known.value]
    x_fact
  have u4 := s.u4
  have code' := s.hashing.env.code .hashTx
  x_run code'
  x_run code'
  have dir : BitVec.getLsbD (w 48) 0 = false := s.df
  x_return
  obtain ⟨done, all, buffered⟩ := prior
  rwa [← all, List.append_nil]

end BtcLean.Impl.ISA.X86.Parse
