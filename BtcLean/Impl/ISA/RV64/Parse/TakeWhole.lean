import BtcLean.Impl.ISA.RV64.Parse.TakeTx

/-!
  # A finished transaction in Core on RV64

  Checked claims:
  * `made_tx`: an object with the parts, the flag and both hashes represents the
    transaction.
  * `leads_takeTx`: the constructor makes such an object from the parts at its
    argument, and it clears the argument.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Serialize
open CoreSpend (Data)
open Chain Wide

variable {p : Permissions} {lib : Library} {cell a b : Word} {m heap : Memory}
  {r u : Nat → Word} {tx : Tx} {H : Heap (Data p)} {far : Word → Prop} {n : Nat}

/-- An object with the parts, the flag and both hashes represents the transaction. -/
theorem made_tx (made : Made H rawLayout far b tx m) (copied : Copy m heap a b 56)
    (same : ∀ y, H.taken m y → ¬far y → heap y = m y ∧ H.taken heap y)
    (segwit : readLE heap (a + 56#64) 1 = if tx.isSegWit then 1#64 else 0#64)
    (txid : Spells (a + 57#64) tx.txid.bytes heap)
    (wtxid : Spells (a + 89#64) tx.wtxid.bytes heap) : Made H txLayout far a tx heap := by
  obtain ⟨_, parts, fresh, all⟩ := made
  refine ⟨trivial, parts, fun y mem => ⟨(same y (fresh y mem).1 (fresh y mem).2).2,
    (fresh y mem).2⟩, fun c out shown moved keep => ?_⟩
  have head : Shown p.readable 8 (c, 56) :=
    ⟨shown.aligned, Nat.le_trans (Nat.add_le_add_left (by decide : 56 ≤ 128) _) shown.read.1,
      fun i lt => shown.read.2 i (Nat.lt_trans lt (by decide : 56 < 128))⟩
  have raw := all c out head (fun i lt own => (moved i (Nat.lt_trans lt (by decide : 56 < 128)) (by
    rcases own with own | own | own
    · exact .inl own
    · exact .inr (.inl own)
    · exact .inr (.inr ⟨own, by change i < 56 at lt; omega⟩))).trans (copied i lt))
    fun y mem => (keep y mem).trans (same y (fresh y mem).1 (fresh y mem).2).1
  have raw := (shut_tighter (more := fun y => parts y ∨ Hits (c, 128) y) fun y own =>
    own.imp_right fun hit => Nat.lt_trans hit (by decide : 56 < 128)).raw raw
  obtain ⟨_, inputs, witness, outputs, version, lockTime⟩ := raw
  refine ⟨shut_given shown fun y hit => .inr hit, inputs, witness, outputs, version, lockTime,
    ?_, ?_, ?_⟩
  · exact (moved.field 56 1 (by decide) fun i low high => .inr (.inr ⟨by omega, by omega⟩)).trans
      segwit
  · have size : tx.txid.bytes.length = 32 := tx.txid.length_val
    exact moved.spells 57 (by rw [size]; decide)
      (fun i low high => .inr (.inr ⟨by omega, by omega⟩)) txid
  · have size : tx.wtxid.bytes.length = 32 := tx.wtxid.length_val
    exact moved.spells 89 (by rw [size]; decide)
      (fun i low high => .inr (.inr ⟨by omega, by omega⟩)) wtxid

/-- The body is no longer than the transaction. -/
theorem body_short (short : (Codec.encode tx).length < n) : (Codec.encode tx.body).length < n := by
  refine Nat.lt_of_le_of_lt ?_ short
  cases tx with
  | legacy => exact Nat.le_refl _
  | empty => exact Nat.le_refl _
  | segwit version ins outs time some =>
    change (Codec.encode version ++ (Codec.encode (segwitInputs ins) ++ (Codec.encode outs ++
      Codec.encode time))).length ≤ (Codec.encode version ++ 0x00 :: 0x01 ::
        (Codec.encode (segwitInputs ins) ++ Codec.encode outs ++ encodeElems
        (segwitWitnesses ins) ++
          Codec.encode time)).length
    simp only [List.length_append, List.length_cons]
    omega

/-- The ranges that the constructor uses. -/
abbrev takeRanges (r : Nat → Word) : List (Word × Nat) :=
  [(r 2 - 4576#64, 4576), (r 10, 128), (r 11, 56)]

/-- The changes stay in these ranges. -/
theorem take_ranges (h : Changes (takeWrites r) m heap) : Changes (takeRanges r) m heap :=
  changes_parts h (by simpa using ⟨.inl (by region), .inr (.inl (by region)),
    .inr (.inr (by region))⟩)

/-- The object with sealed bytes. -/
theorem take_body {parts : Word → Prop} {n : Nat} (site : TakeSite p r)
    (raw : RawAt (shut p (Done parts (r 10) 56)) (r 10) tx heap)
    (segwit : readLE heap (r 10 + 56#64) 1 = if tx.isSegWit then 1#64 else 0#64)
    (low : 57 ≤ n) : BodyAt (shut p (Done parts (r 10) n)) (r 10) tx heap := by
  have object := site.object
  refine ⟨shut_given ⟨object.aligned, Nat.le_trans (Nat.add_le_add_left (by decide : 57 ≤ 128) _)
    object.read.1, fun i lt => object.read.2 i (Nat.lt_trans lt (by decide : 57 < 128))⟩
    fun y hit => .inr (Nat.lt_of_lt_of_le hit low), ?_, segwit⟩
  exact (shut_tighter fun y own => own.imp_right fun hit =>
    Nat.lt_of_lt_of_le hit (Nat.le_trans (by decide : 56 ≤ 57) low)).raw raw

/-- The constructor of a transaction. It takes over the parts at A1 and makes the
object at A0. -/
theorem leads_takeTx (env : HashEnv p lib cell m) (site : TakeSite p r)
    (made : Made H rawLayout far (r 11) tx m)
    (mine : ∀ q ∈ takeRanges r, H.Owned m q.1 q.2)
    (hidden : ∀ q ∈ takeRanges r, ∀ y, Hits q y → far y)
    (short : (Codec.encode tx).length < 2 ^ 32) :
    Leads p lib ⟨coreRV64TakeTxBase, r, m⟩
      (Returned ⟨coreRV64TakeTxBase, r, m⟩ (takeWrites r) fun _ heap =>
        Cleared (r 11) heap ∧ Made H txLayout far (r 10) tx heap) := by
  have ⟨_, parts, fresh, all⟩ := made
  have clean {q : Word × Nat} (mem : q ∈ takeRanges r) (y : Word) (own : parts y) : ¬Hits q y :=
    fun hit => (fresh y own).2 (hidden q mem y hit)
  have ⟨link, stack, object, source, one, two, three⟩ := site
  have head : Shown p.readable 8 (r 10, 56) :=
    ⟨object.aligned, Nat.le_trans (Nat.add_le_add_left (by decide : 56 ≤ 128) _) object.read.1,
      fun i lt => object.read.2 i (Nat.lt_trans lt (by decide : 56 < 128))⟩
  have rawNow {u : Nat → Word} {out : Memory} (s : Taking p lib cell r m u out) :
      RawAt (shut p (Done parts (r 10) 56)) (r 10) tx out :=
    all (r 10) out head (Moved.copy s.2.2.2.1) fun y own =>
      take_ranges s.2.2.2.2 y fun q mem => Nat.not_lt.mp (clean mem y own)
  have away {q big : Word × Nat} {n : Nat} (mem : big ∈ takeRanges r) (part : Part q big)
      (gap : Apart q (r 10, n)) (y : Word) (hit : Hits q y) : ¬Done parts (r 10) n y := by
    rintro (own | own)
    · exact clean mem y own (part y hit)
    · exact gap y hit own
  refine (takeStart env site).bind fun t done => ?_
  obtain ⟨pc, u1, m1⟩ := t
  obtain ⟨at_, link1, arg, s⟩ := done
  dsimp only at at_ link1 arg s
  subst at_
  refine (takeFlag site s link1 arg (rawNow s) (away (.head _) (by region) (by region))).bind
    fun t done => ?_
  obtain ⟨pc, u2, m2⟩ := t
  obtain ⟨at_, link2, dst2, arg2, s, segwit, -⟩ := done
  dsimp only at at_ link2 dst2 arg2 s segwit
  subst at_
  refine (takeTxid site s link2 dst2 arg2 ⟨take_body site (rawNow s) segwit (Nat.le_refl 57),
    away (.head _) (by region) (by region), away (.tail _ (.head _)) (by region) (by region)⟩
    (body_short short)).bind fun t done => ?_
  obtain ⟨pc, u3, m3⟩ := t
  obtain ⟨at_, link3, dst3, arg3, s, txid, changes⟩ := done
  dsimp only at at_ link3 dst3 arg3 s txid changes
  subst at_
  have segwit : readLE m3 (r 10 + 56#64) 1 = if tx.isSegWit then 1#64 else 0#64 := by
    rw [← segwit]
    exact read_copied (changes_copy changes (by simpa using ⟨by region, by region⟩))
  have size : tx.txid.bytes.length = 32 := tx.txid.length_val
  have known : BytesAt (shut p (Done parts (r 10) 89)) (r 10 + 57#64) tx.txid.bytes m3 := by
    refine ⟨?_, ?_, txid⟩
    · rw [size]
      refine shut_given (shown_slice object.toShown (o := 57) (by decide)) fun y hit => .inr ?_
      exact (show Part (r 10 + 57#64, 32) (r 10, 89) by region) y hit
    · have := object.read.1
      dsimp only at this
      rw [size, BitVec.toNat_add, show (57#64).toNat = 57 from rfl]
      omega
  refine (takeWtxid site s link3 dst3 arg3 ⟨take_body site (rawNow s) segwit (by decide),
    away (.head _) (by region) (by region), away (.tail _ (.head _)) (by region) (by region)⟩
    ⟨known, short⟩).bind fun t done => ?_
  obtain ⟨pc, u4, m4⟩ := t
  obtain ⟨at_, s, wtxid, changes⟩ := done
  dsimp only at at_ s wtxid changes
  subst at_
  have segwit : readLE m4 (r 10 + 56#64) 1 = if tx.isSegWit then 1#64 else 0#64 := by
    rw [← segwit]
    exact read_copied (changes_copy changes (by simpa using ⟨by region, by region⟩))
  have txid : Spells (r 10 + 57#64) tx.txid.bytes m4 :=
    spells_across txid changes size (by region)
  refine (takeEnd site s).mono fun t ⟨back, after, same⟩ => ⟨back, after, ?_⟩
  rw [same]
  refine ⟨s.2.2.1, made_tx made s.2.2.2.1 (fun y own free => ?_) segwit txid wtxid⟩
  exact (Since.changes (take_ranges s.2.2.2.2) mine).keeps y own fun q mem =>
    Nat.not_lt.mp fun hit => free (hidden q (by simpa using mem) y hit)

end BtcLean.Impl.ISA.RV64.Parse
