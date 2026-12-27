import BtcLean.Impl.ISA.RV64.ModelVerdict
import BtcLean.Impl.ISA.Spend.MutedInput

/-!
  # A long input script in the example on RV64

  An input script in a block can have up to one million bytes, but no script with more than 10,000
  bytes is valid. The first example memory has no space for such a script. This memory holds the
  transaction with an empty script at first. Then the record of the signed input gets a pointer to
  the long script above all other data.

  Checked claims:
  * NewEngine finds the long script in the record of the signed input.
  * btcd refuses the spend, and so does the full Script check.
-/

namespace BtcLean.Impl.ISA.RV64.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.RV64.Runtime (library)
open BtcLean.Impl.ISA.Spend (mute muted muted_inputs)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script
open BtcLean.Serialize

variable {c : Scene} {flags : Script.Flags} {coins : List Coin} {tx : Tx} {coin : Coin}
  {amount link purse object cache a v x : Word} {sig : List UInt8} {m : Memory}
  {methods : List Word}

/-- The address of a long input script. -/
def far : Word := 0xf8000000000000

/-- The slice of the input script in the record of the signed input, and the bytes of the
script. -/
def farther (sig : List UInt8) : List Segment :=
  [.field 0x4028 far, .field 0x4030 (word sig.length), .field 0x4038 (word sig.length),
    .image far (sig.map UInt8.toBitVec).toArray]

/-- The scene without the script of the signed input. -/
def Scene.quiet (c : Scene) : Scene :=
  { c with body := muted c.body c.index c.input, input := mute c.input }

/-- The memory of a scene with a long input script. -/
def Scene.distant (c : Scene) : Memory := Segment.loadWith c.quiet.start (farther c.sig)

/-- The new segments follow each other. -/
private theorem farther_ordered (small : sig.length ≤ 2 ^ 20) :
    Segment.ordered 0x4028 (farther sig) = true := by
  have at_ : far.toNat = 0xf8000000000000 := rfl
  simp only [farther, Segment.ordered, Segment.field, Segment.image, List.size_toArray,
    List.length_map, at_, Bool.and_eq_true, decide_eq_true_eq, BitVec.reduceToNat]
  exact ⟨by omega, by omega, by omega, by omega, trivial⟩

/-- They change only the slice in the record and the area of the long script. -/
theorem farther_outside (small : sig.length ≤ 2 ^ 20)
    (away : x.toNat < 0x4028 ∨ 0x4040 ≤ x.toNat ∧ x.toNat < 0xf8000000000000) :
    Segment.loadWith m (farther sig) x = m x := by
  refine Segment.outsideWith fun part mem => ?_
  have := x.isLt
  simp only [farther, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · change 8 ≤ (x - 0x4028).toNat
    rw [BitVec.toNat_sub, show (0x4028 : Word).toNat = 0x4028 from rfl]
    omega
  · change 8 ≤ (x - 0x4030).toNat
    rw [BitVec.toNat_sub, show (0x4030 : Word).toNat = 0x4030 from rfl]
    omega
  · change 8 ≤ (x - 0x4038).toNat
    rw [BitVec.toNat_sub, show (0x4038 : Word).toNat = 0x4038 from rfl]
    omega
  change (sig.map UInt8.toBitVec).toArray.size ≤ (x - far).toNat
  rw [List.size_toArray, List.length_map, BitVec.toNat_sub,
    show far.toNat = 0xf8000000000000 from rfl]
  omega

/-- The scene without the script is one of the first memory. -/
theorem quiet_fits (bounds : Spend.TxLimits c.body)
    (selected : c.body.inputs.val[c.index]? = some c.input) (short : c.pk.length ≤ 10000)
    (witness : Spend.WitnessFits c.items) : c.quiet.Fits :=
  ⟨bounds.muted, Spend.muted_selected selected, Nat.zero_le _, short, witness⟩

/-- The memory holds the images. -/
theorem distant_based (l : c.quiet.Fits) (small : c.sig.length ≤ 2 ^ 20) : Based c.distant :=
  l.based.keep fun _ low high => farther_outside small (.inr (by omega))

/-- A field of the caller that does not change. -/
private theorem kept_field (small : sig.length ≤ 2 ^ 20)
    (h : Spend.Field (DataAccess permissions.readable) m root a v)
    (away : a.toNat + 8 ≤ 0x4028 ∨ 0x4040 ≤ a.toNat ∧ a.toNat + 8 ≤ 0xf8000000000000) :
    Spend.Field (DataAccess permissions.readable) (Segment.loadWith m (farther sig)) root a v :=
  ⟨h.1, h.2.1, (Spend.TxRead.Spans.keep (P := fun x : Word => x.toNat < 0x4028 ∨
    0x4040 ≤ x.toNat ∧ x.toNat < 0xf8000000000000) (fun _ h => farther_outside small h)
      (interval (by omega) fun x lo hi => by omega)).trans h.2.2⟩

/-- A new field. -/
private theorem new_field (low : Low a 8) (lined : a.toNat % 8 = 0) (eq : readLE m a 8 = v) :
    Spend.Field (DataAccess permissions.readable) m root a v :=
  ⟨low.read lined, low.apart (by decide) (by decide), eq⟩

/-- The arguments of NewEngine. The input script is the long one. -/
def distantEntry (l : c.quiet.Fits) (small : c.sig.length ≤ 2 ^ 20) :
    Spend.Entry (DataAccess permissions.readable) c.distant root
      (handing cache c flags amount link purse object 13)
      (handing cache c flags amount link purse object 14) c.index c.body.inputs.val.length
      c.sig.length :=
  let e := entry (purse := purse) (object := object) (cache := cache) l flags amount link
  { slots := 0x1000000
    input := 0x4000
    script := far
    cap := word c.sig.length
    valid := e.valid.trans_eq muted_inputs
    fits := muted_inputs.symm.trans_lt e.fits
    index := rfl
    size := by
      have one := kept_field small e.size
        (.inl (show ((0x2000 : Word) + 16).toNat + 8 ≤ 0x4028 by decide))
      rwa [show c.quiet.body.inputs.val.length = c.body.inputs.val.length from muted_inputs] at one
    data := kept_field small e.data
      (.inl (show ((0x2000 : Word) + 8).toNat + 8 ≤ 0x4028 by decide))
    slot := by
      have few : c.index ≤ 2 ^ 15 := e.valid.le.trans l.bounds.inputs
      have pos : ((0x1000000 : Word) + (word c.index <<< 3)).toNat = 0x1000000 + 8 * c.index := by
        simp only [word, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
          Nat.shiftLeft_eq, BitVec.reduceToNat]
        omega
      have away : 0x4040 ≤ ((0x1000000 : Word) + (word c.index <<< 3)).toNat ∧
          ((0x1000000 : Word) + (word c.index <<< 3)).toNat + 8 ≤ 0xf8000000000000 := by
        rw [pos]
        omega
      exact kept_field small e.slot (.inr away)
    ptr := new_field (a := 0x4028) (.inl (by decide)) (by decide)
      (Segment.readFieldWith (i := 0) (farther_ordered small) rfl)
    length := new_field (a := 0x4030) (.inl (by decide)) (by decide)
      (Segment.readFieldWith (i := 1) (farther_ordered small) rfl)
    capacity := new_field (a := 0x4038) (.inl (by decide)) (by decide)
      (Segment.readFieldWith (i := 2) (farther_ordered small) rfl) }

/-- The caller gives the long script, and all frames miss it. -/
theorem far_aside (small : sig.length ≤ 2 ^ 20) : Aside far sig.length := by
  have at_ : far.toNat = 0xf8000000000000 := rfl
  refine ⟨interval (by omega) fun x lo hi => .inr (.inr (by omega)), fun b k _ fits j lt => ?_⟩
  have pos : (far + BitVec.ofNat 64 j).toNat = 0xf8000000000000 + j := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, at_]
    omega
  rw [BitVec.toNat_sub, pos]
  omega

/-- The bytes of the long script. -/
theorem far_text (small : sig.length ≤ 2 ^ 20) (j : Nat) (lt : j < sig.length) :
    Segment.loadWith m (farther sig) (far + word j) = sig[j].toBitVec := by
  have one := Segment.installedWith (fallback := m) (farther_ordered small)
    (seg := .image far (sig.map UInt8.toBitVec).toArray) (by simp [farther]) j (by
      change j < (sig.map UInt8.toBitVec).toArray.size
      rwa [List.size_toArray, List.length_map])
  refine one.trans ?_
  simp [Segment.image, lt]

/-- The bytes of the output script. -/
private theorem lock_text (l : c.quiet.Fits) (small : c.sig.length ≤ 2 ^ 20) (j : Nat)
    (lt : j < c.pk.length) : c.distant (0x9000 + word j) = c.pk[j].toBitVec := by
  have short := l.pk
  change c.pk.length ≤ 10000 at short
  refine (farther_outside small (.inr ?_)).trans ((script_text l).2 j lt)
  rw [word, BitVec.toNat_add, BitVec.toNat_ofNat, show (0x9000 : Word).toNat = 0x9000 from rfl]
  omega

/-- In the example, btcd refuses an input script with more than 10,000 bytes, and so does the full
Script check. The caller can pass any pointer to cached hashes. The witness is any one that fits in
a block. -/
theorem distant_refuses (bounds : Spend.TxLimits c.body)
    (selected : c.body.inputs.val[c.index]? = some c.input) (short : c.pk.length ≤ 10000)
    (witness : Spend.WitnessFits c.items) (even : link &&& ~~~1 = link) (body : tx.body = c.body)
    (ordered : coins.length = tx.body.inputs.val.length) (spent : coins[c.index]? = some coin)
    (pk : c.pk = coin.output.scriptPubKey.code.val) (long : 10000 < c.sig.length) :
    Agrees permissions (library arena) respond methods
      (handing cache c flags amount link purse object) c.distant root
      (scriptCheck flags coins c.index tx) := by
  have small := bounds.script selected
  change c.sig.length ≤ 2 ^ 20 at small
  have l := quiet_fits bounds selected short witness
  have h := distant_based l small
  obtain ⟨_, index, input, output, items, outs, keeps⟩ := c
  subst body
  set c : Scene := ⟨tx.body, index, input, output, items, outs, keeps⟩ with here
  have used := start_used h
  have setup := engine_setup h
  have guard : DataAccess permissions.readable (thread + 16) 8 :=
    Low.read (by unfold Low; decide) (by decide)
  have room : (readLE c.distant (thread + 16) 8).toNat < (root + 128).toNat := by
    rw [start_guard h]
    decide
  obtain ⟨clean, push, active⟩ := flag_bits (c := c) (flags := flags) (amount := amount)
    (link := link) (purse := purse) (object := object) (cache := cache)
  have one := far_aside small
  have sigText := far_text (m := c.quiet.start) small
  have pkText := lock_text l small
  have two := (script_low l).2
  have runtime : LongRuntime permissions live respond root
      (handing cache c flags amount link purse object) c.distant := fun _ _ _ _ =>
    box_runtime fun _ => live_calm
  have at_ := distantEntry (cache := cache) (flags := flags) (amount := amount) (link := link)
    (purse := purse) (object := object) l small
  by_cases both : (flags.p2sh && isPayToScriptHash c.pk) = true
  swap
  · exact (refuses_long_input ordered selected spent rfl setup (distantEntry l small) clean push
      (outside_hash (c := c.quiet) l pkText (Bool.eq_false_iff.mpr both)) rfl guard room even
      (objects used) (refusal_image h) runtime long (small.trans_lt (by decide))).agrees
  obtain ⟨on, lock⟩ := Bool.and_eq_true_iff.mp both
  have active : ((handing cache c flags amount link purse object 15).truncate 32).zeroExtend 64 &&&
      1 ≠ 0 := fun off => absurd ((active.mp off).symm.trans on) (by decide)
  have locking := parse_input two l.pk pkText (Spend.parses_of_scriptHash lock)
  by_cases only : isPushOnly c.sig = true
  · -- The script consists of pushes, so NewEngine counts its bytes.
    exact (refuses_long_redeem ordered selected spent rfl setup (distantEntry l small) clean push
      active rfl even (objects used) (fun vm t via => by
        obtain ⟨rfl, -⟩ := object_place via used (by decide) (fun _ => busy_live) (by decide)
        exact (object_clear (by decide) (by decide)).2.1) stack_clear (parser_image h)
      (push_image h) (parse_input one small sigText (Spend.parses_of_isPushOnly only)) locking rfl
      lock only (refusal_image h) runtime long (small.trans_lt (by decide))).agrees
  have bad : isPushOnly c.sig = false := Bool.eq_false_iff.mpr only
  have access : PushOnly.Access permissions (pushStack root) thread far c.sig := by
    by_cases left : Spend.Parses c.sig
    · exact (parse_input one small sigText left).pushAccess (parser_image h) (push_image h)
        stack_clear
    · exact (invalid_input one small sigText left).pushAccess (parser_image h) (push_image h)
        stack_clear
  have size : (word c.sig.length).toNat = c.sig.length := by
    rw [word, BitVec.toNat_ofNat]
    omega
  exact (returns_notPushOnly ordered selected spent on setup (distantEntry l small) clean push
    active rfl even (objects used).1 stack_clear (parser_image h) (push_image h)
    ⟨access, (readable_at one).2, one.1.mono fun _ => given_live, sigText,
      small.trans_lt (by decide), size.ge, size.trans_lt (small.trans_lt (by decide))⟩
    (pk ▸ locking) (congrArg (fun k : List UInt8 => word k.length) pk) (pk ▸ lock) bad
    (push_error h one) push_responses).agrees

/-- The memory of a scene for an input script of any size. -/
def Scene.whole (c : Scene) : Memory := if c.sig.length ≤ 10000 then c.start else c.distant

end BtcLean.Impl.ISA.RV64.Model
