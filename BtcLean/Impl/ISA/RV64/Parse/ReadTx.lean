import BtcLean.Impl.ISA.RV64.Parse.TxEnd
import BtcLean.Impl.ISA.RV64.Parse.TxForms

/-!
  # Core's transaction reader on RV64

  Checked claims:
  * `leads_readTx`: the function agrees with the decoder of the specification.
    For valid bytes the caller's shared pointer refers to an object in new
    memory that represents the transaction, with both hashes. For other bytes
    the function throws.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE put)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Serialize
open CoreSpend (Data)
open CoreSha (Back)
open Chain Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {cell kind v a b o : Word}
  {size : Nat} {bs : List UInt8} {m m0 : Memory} {r : Nat → Word}

/-- The outcome of the reader. The shared pointer is at `h`. -/
abbrev TxParsed (H : Heap (Data p)) (r : Nat → Word) (m : Memory) (a b h : Word) (size : Nat)
    (bs : List UInt8) : State → Prop :=
  Parsed H 3 ⟨coreRV64ReadTxBase, r, m⟩ a b size
    [(a, 32), (h, 16), (r 2 - 4992#64, 4992)] bs (Codec.decode (α := Tx) bs)
    fun tx _ heap => Made H refLayout (H.taken m) h tx heap

/-- The run behind the last vector. -/
theorem txFinish {ver : UInt32} {tail : List UInt8} (site : TxSite p r a b size)
    (owns0 : ReaderOwns H r a b (r 11) size 4992 16 m0)
    (owns : ReaderOwns H r a b (r 11) size 4992 16 m) (block : RowBlock H m0 o 184 m)
    (first : Since H [] [(a, 32), (r 2 - 4992#64, 4992)] 1 m0 m)
    (empty : readLE m (r 11 + 8#64) 8 = 0#64)
    (room : Room H m (3 * tail.length + 100 + scriptRoom)) (small : bs.length ≤ streamLimit)
    (found : Codec.decode (α := UInt32) bs = some (ver, tail)) (less : tail.length + 4 = bs.length)
    (t : State) (s : TxDrafted p lib H cell kind v r m a b size o ver (3 * tail.length) tail t) :
    Leads p lib t (TxParsed H r m0 a b (r 11) size bs) := by
  rcases s with ⟨c, rest, xs, ys, make, at_, s⟩ | ⟨none, thrown⟩
  swap
  · exact .done (.inr ⟨by rw [tx_some found, none], thrown⟩)
  obtain ⟨pc, u, heap⟩ := t
  dsimp only at at_ s
  subst at_
  have ⟨mid, ins, outs, plan, fits, paid, took, u2, u22, kept⟩ := s
  refine (txTime site owns mid (room.after mid.since (by unfold scriptRoom; omega)) u2 u22
    kept).bind fun t done => ?_
  rcases done with ⟨long, at_, u2, kept, text, next, step⟩ | ⟨few, thrown⟩
  swap
  · refine .done (.inr ⟨?_, thrown⟩)
    rw [tx_some found, plan, word32_none few]
    rfl
  obtain ⟨pc, u, m2⟩ := t
  dsimp only at at_ u2 kept text next step
  subst at_
  obtain ⟨time, last, value⟩ := word32_some long
  have decoded : Codec.decode (α := Tx) bs = some (make time, rest.drop 4) := by
    rw [tx_some found, plan, last]
    rfl
  have short : (Codec.encode (make time)).length < 2 ^ 32 := by
    have := congrArg List.length (Codec.decode_canonical _ _ _ decoded)
    rw [List.length_append] at this
    unfold streamLimit at small
    exact Nat.lt_of_le_of_lt (by omega) (by decide : 4000000 < 2 ^ 32)
  have ⟨link, stack, _, one, two, three, four, _, _, _, eight⟩ := site
  have low := mid.since.owned owns.stack
  have inside : ∀ q ∈ [] ++ [(a, 32), (r 2 - 276#64, 4)], ∀ y, Hits q y → H.taken m y := by
    simp only [List.nil_append, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
      implies_true, and_true]
    exact ⟨fun y hit => owns.stream.hit (r := (a, 32)) hit, fun y hit =>
      owns.stack.hit (r := (r 2 - 4992#64, 4992))
        ((show Part (r 2 - 276#64, 4) (r 2 - 4992#64, 4992) by region) y hit)⟩
  have head (d : Word) (part : Part (d, 24) (r 2 - 4992#64, 4992))
      (gap : Apart (r 2 - 276#64, 4) (d, 24)) : Copy heap m2 d d 24 :=
    step.copy (taken_part low part) (by simpa using ⟨(one.symm).mono_right part, gap⟩)
  have ins := ins.since step inside (.copy (head _ (by region) (by region)))
  have outs := outs.since step inside (.copy (head _ (by region) (by region)))
  refine (txMake site owns0 owns block next ins outs (value _ _ text) (fits time) short u2
    kept).bind fun t built => ?_
  refine (txLeave site owns0 owns block first next.since empty t built).mono
    fun t ⟨back, all, feed, made⟩ => ?_
  refine .inl ⟨make time, _, decoded, ?_, back, all.less ?_, feed, made⟩
  · rw [List.length_drop]
    omega
  · unfold cost
    rw [List.length_drop]
    omega

set_option maxRecDepth 65536 in
/-- The transaction reader of Core agrees with the decoder of the specification.
The shared pointer of the caller is empty at the start. -/
theorem leads_readTx (env : ParseHost p lib H cell kind v m) (site : TxSite p r a b size)
    (owns : ReaderOwns H r a b (r 11) size 4992 16 m) (feed : StreamAt p H a b size bs m)
    (pair : PairAt p H (r 10) a m) (allow : WitnessAllowed p (r 10) m)
    (empty : readLE m (r 11 + 8#64) 8 = 0#64)
    (room : Room H m (3 * bs.length + 100 + scriptRoom)) :
    Leads p lib ⟨coreRV64ReadTxBase, r, m⟩ (TxParsed H r m a b (r 11) size bs) := by
  refine (txStart site owns env feed pair allow room).bind fun t done => ?_
  rcases done with ⟨o, ver, tail, found, less, at_, t10, t11, s⟩ | ⟨none, thrown⟩
  swap
  · exact .done (.inr ⟨tx_none none, thrown⟩)
  obtain ⟨pc, u, heap⟩ := t
  dsimp only at at_ t10 t11 s
  subst at_
  obtain ⟨mid, block, u2, u22, u8, kept, ins, outs⟩ := s
  have step := mid.since
  have owns' : ReaderOwns H r a b (r 11) size 4992 16 heap :=
    ⟨step.owned owns.stack, step.owned owns.object, step.owned owns.stream, step.owned owns.bytes,
      step.owned owns.pair⟩
  have empty' : readLE heap (r 11 + 8#64) 8 = 0#64 := by
    have ⟨_, _, _, _, _, three, _, five, _, _, _⟩ := site
    have same := step.copy owns.object (by simpa using ⟨five.symm, three⟩)
    rv_fact
  have left : Room H heap (3 * tail.length + 100 + scriptRoom) := room.after step (by omega)
  exact (txParts site owns' mid.rebase u2 u22 u8 t10 t11 kept ins outs left).bind
    (txFinish site owns owns' block step empty' left feed.short found less)

end BtcLean.Impl.ISA.RV64.Parse
