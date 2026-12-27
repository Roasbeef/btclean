import BtcLean.Impl.ISA.Spend.MutedInput
import BtcLean.Impl.ISA.Spend.WitnessSize
import BtcLean.Impl.ISA.X86.EngineAgrees
import BtcLean.Impl.ISA.X86.ModelScriptErrors
import BtcLean.Impl.ISA.X86.ModelWitnessCaller

/-!
  # A long input script in the example on x86-64

  An input script in a block can have up to one million bytes, but no script with more than 10,000
  bytes is valid. The first example memory has no space for such a script. This memory holds the
  transaction with an empty script at first. Then the record of the signed input gets a pointer to
  the long script above the stack.

  Checked claims:
  * NewEngine finds the long script in the record of the signed input.
  * btcd refuses the spend, and so does the full Script check.
-/

namespace BtcLean.Impl.ISA.X86.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment)
open BtcLean.Impl.ISA.Spend (WitnessFits mute muted muted_inputs)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.WitnessFixture (Room)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.X86.OpCheckSig (Lasting)
open BtcLean.Script
open BtcLean.Serialize

variable {body : TxBody} {i n : Nat} {input : TxIn} {sig pk : List UInt8}
  {items : List (List UInt8)} {flags : Script.Flags} {f : Flags} {coins : List Coin} {tx : Tx}
  {coin : Coin} {amount cache x : Word} {given : Given} {m : Memory} {sc : Word}

/-- The address of a long input script. -/
def far : Word := 0x7f4000000000

/-- The slice of the input script in the record of the signed input, and the bytes of the
script. -/
def farther (sig : List UInt8) : List Segment :=
  [.field 0x4028 far, .field 0x4030 (word sig.length), .field 0x4038 (word sig.length),
    .image far (sig.map UInt8.toBitVec).toArray]

/-- The memory with the long input script `sig` for the input `i`. -/
def distant (body : TxBody) (i : Nat) (input : TxIn) (sig pk : List UInt8)
    (items : List (List UInt8)) (given : Given) : Memory :=
  Segment.loadWith (stocked (muted body i input) i (mute input) [] pk items given) (farther sig)

/-- The transaction without the script fits in the first memory. -/
theorem muted_fits (bounds : Spend.TxLimits body) (selected : body.inputs.val[i]? = some input)
    (short : pk.length ≤ 10000) : Fits (muted body i input) i (mute input) [] pk := by
  exact fits_of bounds.muted (Spend.muted_selected selected) rfl (Nat.zero_le _) short

/-- The new segments follow each other. -/
private theorem farther_ordered (small : sig.length ≤ 2 ^ 20) :
    Segment.ordered 0x4028 (farther sig) = true := by
  have at_ : far.toNat = 0x7f4000000000 := rfl
  simp only [farther, Segment.ordered, Segment.field, Segment.image, List.size_toArray,
    List.length_map, at_, Bool.and_eq_true, decide_eq_true_eq, BitVec.reduceToNat]
  exact ⟨by omega, by omega, by omega, by omega, trivial⟩

/-- They change only the slice in the record and the area of the long script. -/
theorem farther_outside (small : sig.length ≤ 2 ^ 20)
    (away : x.toNat < 0x4028 ∨ 0x4040 ≤ x.toNat ∧ x.toNat < 0x7f4000000000) :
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
    show far.toNat = 0x7f4000000000 from rfl]
  omega

/-- The memory agrees with the first one outside the record. -/
theorem distant_based (r : Room ledge items) (small : sig.length ≤ 2 ^ 20) :
    Based (muted body i input) i (mute input) [] pk (distant body i input sig pk items given) :=
  fun _ few away => (farther_outside small (by omega)).trans (stocked_based r _ few away)

/-- A field of the caller that does not change. -/
private theorem kept_field {a v : Word} {m : Memory} (small : sig.length ≤ 2 ^ 20)
    (h : Spend.Field (UserSpan permissions.readable) m old a v)
    (away : a.toNat + 8 ≤ 0x4028 ∨ 0x4040 ≤ a.toNat ∧ a.toNat + 8 ≤ 0x7f4000000000) :
    Spend.Field (UserSpan permissions.readable) (Segment.loadWith m (farther sig)) old a v :=
  ⟨h.1, h.2.1, (Spend.TxRead.Spans.keep (P := fun x : Word => x.toNat < 0x4028 ∨
    0x4040 ≤ x.toNat ∧ x.toNat < 0x7f4000000000) (fun _ h => farther_outside small h)
      (interval (by omega) fun x lo hi => by omega)).trans h.2.2⟩

/-- The arguments of NewEngine. The input script is the long one. -/
def distantEntry (l : Fits (muted body i input) i (mute input) [] pk) (r : Room ledge items)
    (small : sig.length ≤ 2 ^ 20) :
    Spend.Entry (UserSpan permissions.readable) (distant body i input sig pk items given) old
      0x2000 (word i) i body.inputs.val.length sig.length where
  slots := 0x1000000
  input := 0x4000
  script := far
  cap := word sig.length
  valid := l.complete.valid.trans_eq muted_inputs
  fits := (muted_inputs.symm.trans_le l.bounds.inputs).trans_lt (by decide)
  index := rfl
  size := by
    have one := kept_field small (stockedEntry (given := given) l r).size (.inl (by decide))
    rwa [muted_inputs] at one
  data := kept_field small (stockedEntry (given := given) l r).data (.inl (by decide))
  slot := by
    obtain ⟨eq, -⟩ := slot_at (l.complete.valid.le.trans l.bounds.inputs)
    have few := l.complete.valid.le.trans l.bounds.inputs
    have pos : ((0x1000000 : Word) + (word i <<< 3)).toNat = 0x1000000 + 8 * i := by
      rw [eq, BitVec.toNat_add, word, BitVec.toNat_ofNat]
      change (0x1000000 + _) % _ = _
      omega
    exact kept_field small (stockedEntry (given := given) l r).slot (.inr (by rw [pos]; omega))
  ptr :=
    have low : Low (0x4028 : Word) 8 := .inl (by decide)
    ⟨low.read, low.apart (by decide) (by decide),
      Segment.readFieldWith (i := 0) (farther_ordered small) rfl⟩
  length :=
    have low : Low (0x4030 : Word) 8 := .inl (by decide)
    ⟨low.read, low.apart (by decide) (by decide),
      Segment.readFieldWith (i := 1) (farther_ordered small) rfl⟩
  capacity :=
    have low : Low (0x4038 : Word) 8 := .inl (by decide)
    ⟨low.read, low.apart (by decide) (by decide),
      Segment.readFieldWith (i := 2) (farther_ordered small) rfl⟩

/-- NewEngine can read the long script. -/
theorem far_input (l : Fits (muted body i input) i (mute input) [] pk)
    (small : sig.length ≤ 2 ^ 20) :
    ScriptInput permissions Relied (distant body i input sig pk items given) old thread far
      (word sig.length) sig := by
  have at_ : far.toNat = 0x7f4000000000 := rfl
  have all {P : Word → Prop} (one : ∀ x : Word, 0x7f4000000000 ≤ x.toNat → x.toNat < 2 ^ 47 →
      P x) : Span P far sig.length :=
    interval (by omega) fun x lo hi => one x (by omega) (by omega)
  refine script_anywhere l (by omega)
    (all fun x lo hi => ⟨hi, Nat.le_trans (by decide) lo, hi⟩)
    (all fun x lo _ => .inr (by omega)) (fun low high j hj => ?_) fun j hj => ?_
  · have at_ : (far + BitVec.ofNat 64 j).toNat = 0x7f4000000000 + j := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, at_]
      omega
    rw [BitVec.toNat_sub, at_]
    omega
  have one := Segment.installedWith
    (fallback := stocked (muted body i input) i (mute input) [] pk items given)
    (farther_ordered small) (seg := .image far (sig.map UInt8.toBitVec).toArray)
    (by simp [farther]) j (by
      change j < (sig.map UInt8.toBitVec).toArray.size
      rwa [List.size_toArray, List.length_map])
  refine one.trans ?_
  simp [Segment.image, hj]

/-- In the example, btcd refuses an input script with more than 10,000 bytes, and so does the full
Script check. The caller passes nil or a fetcher, with or without cached hashes. The witness is any
one that fits in a block. -/
theorem engine_refuses_far (bounds : Spend.TxLimits tx.body)
    (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (left : input.scriptSig.code.val = sig) (right : coin.output.scriptPubKey.code.val = pk)
    (long : 10000 < sig.length) (short : pk.length ≤ 10000)
    (fits : WitnessFits (tx.inputWitness i)) :
    Agrees permissions (Services.loopLibrary arena) Relied Fixed (Lasting Relied old) respond
      (distant tx.body i input sig pk (tx.inputWitness i) given)
      (asking flags i pk amount cache sc) f old 0 0x400000 far (word sig.length) sig
      (scriptCheck flags coins i tx) := by
  have l := muted_fits (pk := pk) bounds selected short
  have r := ledge_room fits.count (fits.flatten.trans (by decide))
  have small : sig.length ≤ 2 ^ 20 := left ▸ bounds.script selected
  have h := distant_based (body := tx.body) (i := i) (input := input) (pk := pk) (given := given) r
    small
  subst left right
  have refused := (h.caller (flags := flags) (amount := amount) (cache := cache) (sc := sc) (f := f)
    l (distantEntry l r small) (far_input l small)).refuses
    (tx := tx) (input := input) (coin := coin) (coins := coins) (h.errors l) ordered selected spent
    fun good => absurd good.1.1 (by omega)
  exact refused.elim (fun one => .inr (.inr (.inl one)))
    fun one => .inr (.inr (.inr (.inr (.inl one))))

/-- The address of an input script of any size. -/
def place (sig : List UInt8) : Word := if sig.length ≤ 10000 then 0xc000 else far

/-- The memory of the example for an input script of any size. -/
def placed (body : TxBody) (i : Nat) (input : TxIn) (sig pk : List UInt8)
    (items : List (List UInt8)) (given : Given) : Memory :=
  if sig.length ≤ 10000 then stocked body i input sig pk items given
  else distant body i input sig pk items given

end BtcLean.Impl.ISA.X86.Model
