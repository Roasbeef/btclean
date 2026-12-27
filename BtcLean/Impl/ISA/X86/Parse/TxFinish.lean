import BtcLean.Impl.ISA.RV64.Parse.ReadScript
import BtcLean.Impl.ISA.X86.Parse.TxLeave
import BtcLean.Impl.ISA.X86.Parse.TxTime

/-!
  # From the last vector of a transaction to the return on x86-64

  Every form of the encoding ends in the same way: the lock time, the
  constructor and the shared pointer.

  Checked claims:
  * `txFinish`: from the code for the lock time the reader returns the decoded
    transaction, or throws when the decoder of the specification refuses it.
-/

namespace BtcLean.Impl.ISA.X86.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Since)
open BtcLean.Impl.ISA.RV64.Parse (Made Room RowBlock StreamAt refLayout scriptRoom streamLimit
  cost tx_some word32_none failRoom)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Serialize
open Chain Wide

/-- The outcome of the reader of a transaction. The shared pointer is at `h`. -/
abbrev TxParsed {p : Permissions} (H : Heap (UserData p)) (r : Nat → Word) (f : Flags)
    (m : Memory) (fs a b h : Word) (size : Nat) (bs : List UInt8) : State → Prop :=
  Parsed H 3 ⟨coreAMD64ReadTxBase, r, f, m, fs⟩ a b size
    [(a, 32), (h, 16), (r 4 - 4920#64, 4928)] bs (Codec.decode (α := Tx) bs)
    fun tx _ heap => Made H refLayout (H.taken m) h tx heap

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs kind v a b q : Word}
  {size : Nat} {ver : UInt32} {bs tail : List UInt8} {m0 m : Memory} {r : Nat → Word}
  {f : Flags}

/-- The run behind the last vector. -/
theorem txFinish (site : TxSite p r (readLE m0 (r 4) 8) a b size)
    (owns0 : ReaderOwns H r a b (r 6) size 4920 4928 16 m0)
    (owns : ReaderOwns H r a b (r 6) size 4920 4928 16 m) (block : RowBlock H m0 q 144 m)
    (first : Since H [] [(a, 32), (r 4 - 4824#64, 4832)] 1 m0 m)
    (empty : readLE m (r 6 + 8#64) 8 = 0#64)
    (room : Room H m (3 * tail.length + 100 + scriptRoom)) (small : bs.length ≤ streamLimit)
    (found : Codec.decode (α := UInt32) bs = some (ver, tail)) (less : tail.length + 4 = bs.length)
    (t : State)
    (s : TxDrafted p lib H fs kind v (readLE m0 (r 4) 8) r m a b size q ver (3 * tail.length)
      tail t) :
    Leads p lib t (TxParsed H r f m0 fs a b (r 6) size bs) := by
  rcases s with ⟨c, rest, xs, ys, make, at_, tls, s⟩ | ⟨none, thrown⟩
  swap
  · exact .done (.inr ⟨by rw [tx_some found, none], thrown⟩)
  obtain ⟨pc, u, g, heap, fs'⟩ := t
  dsimp only at at_ tls s
  subst at_ tls
  have paid := s.paid
  have mid := s.mid
  refine (txTime site owns s (room.after mid.since (by unfold scriptRoom; omega))).bind
    fun t done => ?_
  rcases done with ⟨time, rest', last, took, at_, tls, u4, back, u5, u7, u6, df, next, ins, outs,
    lock⟩ | ⟨few, thrown⟩
  swap
  · refine .done (.inr ⟨?_, thrown⟩)
    rw [tx_some found, s.plan, few]
    rfl
  obtain ⟨pc, w, g2, m2, fs2⟩ := t
  dsimp only at at_ tls u4 back u5 u7 u6 df next ins outs lock
  subst at_ tls
  have decoded : Codec.decode (α := Tx) bs = some (make time, rest') := by
    rw [tx_some found, s.plan, last]
    rfl
  have short : (Codec.encode (make time)).length < 2 ^ 32 := by
    have := congrArg List.length (Codec.decode_canonical _ _ _ decoded)
    rw [List.length_append] at this
    unfold streamLimit at small
    exact Nat.lt_of_le_of_lt (by omega) (by decide : 4000000 < 2 ^ 32)
  refine (txMake site owns0 owns block next ins outs lock (s.fits time) short u4 u7 u6 u5 df
    back).bind fun t built => ?_
  refine (txLeave (f := f) site owns0 owns block first next.since empty t built).mono
    fun t ⟨ret, all, feed, made⟩ => ?_
  have short' := s.less
  refine .inl ⟨make time, rest', decoded, by omega, ret, all.less ?_, feed, made⟩
  unfold cost
  omega

end BtcLean.Impl.ISA.X86.Parse
