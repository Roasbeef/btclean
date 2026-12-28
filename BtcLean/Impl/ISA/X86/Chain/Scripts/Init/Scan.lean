import BtcLean.Impl.ISA.BlockImages.CoreInitAMD64
import BtcLean.Impl.ISA.RV64.Chain.Connect.OutputsAt
import BtcLean.Impl.ISA.RV64.Chain.Objects.TxAt
import BtcLean.Impl.ISA.RV64.Chain.Scripts.Init.SpentScripts
import BtcLean.Impl.ISA.RV64.Chain.Scripts.PreparesData
import BtcLean.Impl.ISA.RV64.Chain.Reached
import BtcLean.Impl.ISA.RV64.Chain.Slices
import BtcLean.Impl.ISA.X86.Chain.OutsideCalls
import BtcLean.Impl.ISA.X86.Chain.Reached

/-!
  # The loop of `Init` over the inputs on x86-64

  `Init` looks at the witness and the spent script of each input to see which
  hashes it needs. An input with a witness needs the BIP341 hashes if the
  script has the taproot shape, and the BIP143 hashes otherwise. The loop stops
  early once it has seen both.

  Checked claims:
  * `leads_inputScan`: the loop ends with a flag for each kind of hash that an
    input needs.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.RV64.Chain (keeps_after)
open BtcLean.Impl.ISA.RV64.Chain (OutputsAt TaprootShape UsesSegwit UsesTaproot StackAt
  owned_slice)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs b w0 z : Word}
  {heap : Memory} {u : Nat → Word} {g : Flags} {tx : Tx} {coins : List Coin}
  {outs : List (List UInt8 × Word)} {i k : Nat} {seg tap : Bool}

/-- The places where the loop can leave, with what the flags say there. At
`+406` the code computes the hashes, with the BIP143 flag in BL and the BIP341
flag in R15B. `+539` is the exit. -/
def ScanExit (tx : Tx) (coins : List Coin) (pc : Word) (q : Nat → Word) : Prop :=
  pc = coreAMD64InitDataBase + 539#64 ∧ ¬UsesSegwit tx coins ∧ ¬UsesTaproot tx coins ∨
    pc = coreAMD64InitDataBase + 406#64 ∧ ∃ seg tap : Bool,
      (q 3).setWidth 8 = (if seg then 1#8 else 0#8) ∧
        (q 15).setWidth 8 = (if tap then 1#8 else 0#8) ∧
          (UsesSegwit tx coins → seg = true) ∧ (UsesTaproot tx coins → tap = true)

/-- The register of a flag. -/
private abbrev flag (on : Bool) : Word := if on then 1#64 else 0#64

/-- The registers that the loop does not change. -/
private abbrev still : List Nat := [4, 5, 12]

/-- The flags after the first `i` inputs. -/
private structure Seen (tx : Tx) (coins : List Coin) (i : Nat) (seg tap : Bool) : Prop where
  segwit : ∀ j < i, ∀ lt : j < coins.length, tx.inputWitness j ≠ [] →
    ¬TaprootShape coins[j].output.scriptPubKey.code.val → seg = true
  taproot : ∀ j < i, ∀ lt : j < coins.length, tx.inputWitness j ≠ [] →
    TaprootShape coins[j].output.scriptPubKey.code.val → tap = true
  one : ¬(seg = true ∧ tap = true)

/-- What the loop reads for the inputs. -/
private structure Ready (p : Permissions) (H : Heap (UserData p)) (b w0 this : Word) (tx : Tx)
    (coins : List Coin) (outs : List (List UInt8 × Word)) (m : Memory) : Prop where
  outputs : OutputsAt (user p) H b outs m
  same : outs.map Prod.fst = coins.map (·.output.scriptPubKey.code.val)
  witness : ∀ i < coins.length,
    StackAt (user p) (w0 + BitVec.ofNat 64 (104 * i)) (tx.inputWitness i) m
  object : Owned (reads p) (writes p) 8 (this, 296)
  ready : readLE m (this + 288#64) 1 = 1#64
  few : coins.length < 2 ^ 31

/-- The low byte of a flag after a move of 32 bits. -/
private theorem lowFlag (on : Bool) :
    BitVec.setWidth 8 (BitVec.setWidth 64 (BitVec.setWidth 32 (flag on))) =
      if on then 1#8 else 0#8 := by
  cases on <;> rfl

private theorem neither (low : z.setWidth 8 = 0#8) (one : ¬(seg = true ∧ tap = true)) :
    (if seg then 1#64 else z).setWidth 32 &&& (flag tap).setWidth 32 = 0#32 := by
  cases tap
  · simp [flag]
  · cases seg
    · simp only [flag, Bool.false_eq_true, ↓reduceIte]
      revert low
      bv_decide
    · exact absurd ⟨rfl, rfl⟩ one

/-- A vector is empty if it ends where it starts. -/
private theorem vector_empty {α : Type} {l : List α} {c : Word} {step : Nat} (pos : 0 < step)
    (room : c.toNat + step * l.length < 2 ^ 63)
    (same : c + BitVec.ofNat 64 (step * l.length) = c) : l = [] := by
  have := congrArg (fun w => (w - c).toNat) same
  simp only [BitVec.sub_self] at this
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega)] at this
  have zeroNat : (0#64).toNat = 0 := rfl
  have : step * l.length = 0 := this.trans zeroNat
  exact List.length_eq_zero_iff.mp ((Nat.mul_eq_zero.mp this).resolve_left (by omega))

/-- The low byte of the flag for BIP143 after a move of 32 bits. -/
private theorem lowFirst (low : z.setWidth 8 = 0#8) (on : Bool) :
    BitVec.setWidth 8 (BitVec.setWidth 64 (BitVec.setWidth 32 (if on then 1#64 else z))) =
      if on then 1#8 else 0#8 := by
  rw [BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_setWidth_of_le _ (by decide)]
  cases on
  · exact low
  · rfl

/-- The low byte of both flags together. -/
private theorem lowEither (low : z.setWidth 8 = 0#8) {first second : Bool} :
    BitVec.setWidth 8 (BitVec.setWidth 64
        ((if first then 1#64 else z).setWidth 32 ||| (flag second).setWidth 32)) =
      (if first then 1#8 else 0#8) ||| (if second then 1#8 else 0#8) := by
  cases first <;> cases second <;> simp only [flag, Bool.false_eq_true, ↓reduceIte] <;>
    revert low <;> bv_decide

set_option maxRecDepth 65536 in
/-- One input: the loop goes to the next one, or it leaves with both flags. -/
private theorem scanRound (code : Linked p CoreInitAMD64.image heap)
    (site : Ready p H b w0 (u 12) tx coins outs heap) (lt : i < coins.length)
    (seen : Seen tx coins i seg tap) (df : Forward u)
    (u0 : u 0 = w0 + BitVec.ofNat 64 (104 * i))
    (u1 : u 1 = b + BitVec.ofNat 64 (40 * i) + 8#64) (u13 : u 13 = flag tap)
    (u15 : u 15 = if seg then 1#64 else z) (low : z.setWidth 8 = 0#8) :
    Leads p lib ⟨coreAMD64InitDataBase + 361#64, u, g, heap, fs⟩ fun t =>
      t.mem = heap ∧ t.fsBase = fs ∧ Forward t.regs ∧ Keeps still t.regs u ∧
        (t.pc = coreAMD64InitDataBase + 340#64 ∧ t.regs 0 = u 0 ∧ t.regs 1 = u 1 ∧
            t.regs 2 = u 2 ∧ t.regs 6 = u 6 ∧
            (∃ seg' tap', t.regs 13 = flag tap' ∧ t.regs 15 = (if seg' then 1#64 else z) ∧
              Seen tx coins (i + 1) seg' tap') ∨
          t.pc = coreAMD64InitDataBase + 406#64 ∧ (t.regs 3).setWidth 8 = 1#8 ∧
            (t.regs 15).setWidth 8 = 1#8) := by
  have code' := code .initData
  have object := site.object
  have ready := site.ready
  have item := site.witness i lt
  have header : Shown (reads p) 8 (w0 + BitVec.ofNat 64 (104 * i), 24) := item.header.shown
  obtain ⟨c, first, last, room, -⟩ := item.rows
  have zero := neither (z := z) low seen.one
  have grown : ∀ seg' tap' : Bool, (seg = true → seg' = true) → (tap = true → tap' = true) →
      (tx.inputWitness i ≠ [] → ¬TaprootShape coins[i].output.scriptPubKey.code.val →
        seg' = true) →
      (tx.inputWitness i ≠ [] → TaprootShape coins[i].output.scriptPubKey.code.val →
        tap' = true) →
      ¬(seg' = true ∧ tap' = true) → Seen tx coins (i + 1) seg' tap' := by
    intro seg' tap' one two new new' apart
    refine ⟨fun j jlt jc some other => ?_, fun j jlt jc some shape => ?_, apart⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp jlt with before | rfl
      · exact one (seen.segwit j before jc some other)
      · exact new some other
    · rcases Nat.lt_succ_iff_lt_or_eq.mp jlt with before | rfl
      · exact two (seen.taproot j before jc some shape)
      · exact new' some shape
  x_run code' 340 406
  rw [zero]
  refine leads_branch (fun null => ?_) fun some => ?_
  · have none : tx.inputWitness i = [] := vector_empty (by decide) room null
    x_run code' 340 406
    refine .done ⟨rfl, rfl, by x_fact, by x_fact, .inl ⟨rfl, by x_fact, by x_fact, by x_fact,
      by x_fact, seg, tap, by x_fact, by x_fact, grown _ _ id id (fun h => absurd none h)
      (fun h => absurd none h) seen.one⟩⟩
  have nonempty : tx.inputWitness i ≠ [] := fun none => some (by
    rw [none]
    exact BitVec.add_zero c)
  have count : outs.length = coins.length := by
    have := congrArg List.length site.same
    rwa [List.length_map, List.length_map] at this
  have row := site.outputs.rows i (count ▸ lt)
  have script : (outs[i]'(count ▸ lt)).1 = coins[i].output.scriptPubKey.code.val := by
    have := congrArg (·[i]?) site.same
    simp only [List.getElem?_map, List.getElem?_eq_getElem (count ▸ lt),
      List.getElem?_eq_getElem lt, Option.map_some, Option.some.injEq] at this
    exact this
  have size := row.size
  rw [script] at size
  have count40 : 40 * outs.length ≤ largeLimit := site.outputs.small
  have limit : largeLimit = 268435456 := rfl
  have record : Shown (reads p) 8 (b + BitVec.ofNat 64 (40 * i + 8), 32) := by
    have slice := owned_slice site.outputs.own (o := 40 * i + 8) (k := 32) (by omega)
    refine ⟨?_, slice.read⟩
    have word8 : b.toNat % 8 = 0 := site.outputs.own.aligned
    change (b + BitVec.ofNat 64 (40 * i + 8)).toNat % 8 = 0
    rw [BitVec.toNat_add, toNat_small (by omega)]
    omega
  have at_ : u 1 = b + BitVec.ofNat 64 (40 * i + 8) := by
    rw [u1, BitVec.add_assoc, BitVec.ofNat_add]
  have size' : readLE heap (b + BitVec.ofNat 64 (40 * i + 8) + 28#64) 4 =
      BitVec.ofNat 64 (if coins[i].output.scriptPubKey.code.val.length ≤ 28
        then coins[i].output.scriptPubKey.code.val.length
        else coins[i].output.scriptPubKey.code.val.length + 29) := size
  clear size u1
  x_run code' 340 406
  have short := site.outputs.script_short i (count ▸ lt)
  rw [script] at short
  have is63 : (BitVec.ofNat 64 (if coins[i].output.scriptPubKey.code.val.length ≤ 28
        then coins[i].output.scriptPubKey.code.val.length
        else coins[i].output.scriptPubKey.code.val.length + 29)).setWidth 32 = 63#32 ↔
      coins[i].output.scriptPubKey.code.val.length = 34 := by
    rw [BitVec.setWidth_ofNat_of_le (by decide)]
    constructor
    · intro same
      have := congrArg BitVec.toNat same
      rw [toNat_small32 (by split <;> omega)] at this
      change _ = 63 at this
      split at this <;> omega
    · intro long
      rw [ite_eq_right (by omega), long]
  have other : ¬TaprootShape coins[i].output.scriptPubKey.code.val → ∀ (v : Nat → Word)
      (g' : Flags), Forward v → v 0 = u 0 → v 1 = u 1 → v 2 = u 2 → v 6 = u 6 → v 7 = 1#64 →
      v 13 = flag tap → Keeps still v u →
      Leads p lib ⟨coreAMD64InitDataBase + 330#64, v, g', heap, fs⟩ fun t =>
        t.mem = heap ∧ t.fsBase = fs ∧ Forward t.regs ∧ Keeps still t.regs u ∧
          (t.pc = coreAMD64InitDataBase + 340#64 ∧ t.regs 0 = u 0 ∧ t.regs 1 = u 1 ∧
              t.regs 2 = u 2 ∧ t.regs 6 = u 6 ∧
              (∃ seg' tap', t.regs 13 = flag tap' ∧ t.regs 15 = (if seg' then 1#64 else z) ∧
                Seen tx coins (i + 1) seg' tap') ∨
            t.pc = coreAMD64InitDataBase + 406#64 ∧ (t.regs 3).setWidth 8 = 1#8 ∧
              (t.regs 15).setWidth 8 = 1#8) := by
    intro plain v g' forward v0 v1 v2 v6 v7 v13 kept
    x_run code' 340 406
    refine leads_branch (fun zero => ?_) fun one => ?_
    · have off : tap = false := by
        rw [lowFlag] at zero
        cases tap with
        | false => rfl
        | true => exact absurd zero (by decide)
      subst off
      refine .done ⟨rfl, rfl, by x_fact, by dsimp only; x_keeps, .inl ⟨rfl, by x_fact,
        by x_fact, by x_fact, by x_fact, true, false, by x_fact, by simp only [↓readPut]; rfl,
        grown _ _ (fun _ => rfl) id (fun _ _ => rfl) (fun _ shape => absurd shape plain)
          (by simp)⟩⟩
    have on : tap = true := by
      rw [lowFlag] at one
      cases tap with
      | false => exact absurd rfl one
      | true => rfl
    subst on
    x_run code' 340 406
    refine .done ⟨rfl, rfl, by x_fact, by dsimp only; x_keeps, .inr ⟨rfl, ?_, ?_⟩⟩
    · simp only [↓readPut]
      rfl
    · simp only [↓readPut]
      rfl
  x_run code' 340 406
  refine leads_branch (fun same => ?_) fun differ => ?_
  rotate_left
  · have plain : ¬TaprootShape coins[i].output.scriptPubKey.code.val := fun shape =>
      differ (is63.mpr shape.1)
    exact other plain _ _ (by x_fact) (by x_fact) (by x_fact) (by x_fact) (by x_fact)
      (by x_fact) (by x_fact) (by x_keeps)
  have long34 := is63.mp same
  have long : ¬(outs[i]'(count ▸ lt)).1.length ≤ 28 := by
    rw [script]
    omega
  obtain ⟨pointer, text⟩ : readLE heap (b + BitVec.ofNat 64 (40 * i + 8)) 8 =
        (outs[i]'(count ▸ lt)).2 ∧
      Owned (reads p) (writes p) 1 ((outs[i]'(count ▸ lt)).2, (outs[i]'(count ▸ lt)).1.length) := by
    rcases row.place with ⟨inline, -⟩ | ⟨-, pointer, own, -⟩
    · exact absurd inline long
    · exact ⟨pointer, own⟩
  have start : Shown (reads p) 1 ((outs[i]'(count ▸ lt)).2, 1) := by
    have slice := owned_slice text (o := 0) (k := 1) (by rw [script]; omega)
    rw [BitVec.add_zero] at slice
    exact slice.toShown
  obtain ⟨y, byte, shaped⟩ : ∃ y : UInt8,
      readLE heap (outs[i]'(count ▸ lt)).2 1 = y.toBitVec.setWidth 64 ∧
        (TaprootShape coins[i].output.scriptPubKey.code.val ↔ y = 0x51) := by
    have pos : 0 < coins[i].output.scriptPubKey.code.val.length := by omega
    refine ⟨coins[i].output.scriptPubKey.code.val[0], ?_, ?_⟩
    · have value : heap (outs[i]'(count ▸ lt)).2 =
          coins[i].output.scriptPubKey.code.val[0].toBitVec := by
        have := row.same 0 (by rw [script]; exact pos)
        simpa only [word, BitVec.add_zero, script] using this
      simp [readLE, value]
    · rw [TaprootShape, List.head?_eq_getElem?, List.getElem?_eq_getElem pos]
      rw [Option.some.injEq]
      exact and_iff_right long34
  x_run code' 340 406
  refine leads_branch (fun is51 => ?_) fun not51 => ?_
  rotate_left
  · have plain : ¬TaprootShape coins[i].output.scriptPubKey.code.val := fun shape => not51 (by
      rw [shaped.mp shape]
      decide)
    exact other plain _ _ (by x_fact) (by x_fact) (by x_fact) (by x_fact) (by x_fact)
      (by x_fact) (by x_fact) (by x_keeps)
  have shape : TaprootShape coins[i].output.scriptPubKey.code.val :=
    shaped.mpr (UInt8.toBitVec_inj.mp is51)
  cases seg with
  | false =>
    have al : BitVec.setWidth 8 (BitVec.setWidth 64 (BitVec.setWidth 32 z)) = 0#8 := by
      rw [BitVec.setWidth_setWidth_of_le _ (by decide),
        BitVec.setWidth_setWidth_of_le _ (by decide)]
      exact low
    replace u15 : u 15 = z := u15
    x_run code' 340 406
    refine leads_branch (fun _ => ?_) fun no => absurd al no
    refine .done ⟨rfl, rfl, by x_fact, by dsimp only; x_keeps, .inl ⟨rfl, by x_fact,
      by x_fact, by x_fact, by x_fact, false, true, by simp only [↓readPut]; rfl,
      by simp only [↓readPut, Bool.false_eq_true, ↓reduceIte],
      grown _ _ id (fun _ => rfl) (fun _ other => absurd shape other) (fun _ _ => rfl)
        (by simp)⟩⟩
  | true =>
    have off : tap = false := by
      cases tap with
      | false => rfl
      | true => exact absurd ⟨rfl, rfl⟩ seen.one
    subst off
    replace u15 : u 15 = 1#64 := u15
    x_run code' 340 406
    x_run code' 340 406
    refine .done ⟨rfl, rfl, by x_fact, by dsimp only; x_keeps, .inr ⟨rfl, ?_, ?_⟩⟩
    · simp only [↓readPut]
      rfl
    · simp only [↓readPut]
      rfl

private theorem scanLoop (code : Linked p CoreInitAMD64.image heap)
    (site : Ready p H b w0 (u 12) tx coins outs heap) (left : i + k + 1 = coins.length)
    (seen : Seen tx coins i seg tap) (df : Forward u)
    (u0 : u 0 = w0 + BitVec.ofNat 64 (104 * i))
    (u1 : u 1 = b + BitVec.ofNat 64 (40 * i) + 8#64) (u2 : u 2 = BitVec.ofNat 64 i)
    (u6 : u 6 = BitVec.ofNat 64 coins.length) (u13 : u 13 = flag tap)
    (u15 : u 15 = if seg then 1#64 else z) (low : z.setWidth 8 = 0#8) :
    Leads p lib ⟨coreAMD64InitDataBase + 361#64, u, g, heap, fs⟩ fun t =>
      t.mem = heap ∧ t.fsBase = fs ∧ Forward t.regs ∧ Keeps still t.regs u ∧
        ScanExit tx coins t.pc t.regs := by
  induction k generalizing i seg tap u g with
  | zero =>
    refine (scanRound code site (by omega) seen df u0 u1 u13 u15 low).bind ?_
    rintro ⟨pc, q, g', m, fs'⟩ ⟨same, rfl, forward, kept, after⟩
    dsimp only at same forward kept after
    subst m
    rcases after with ⟨rfl, q0, q1, q2, q6, seg', tap', q13, q15, seen'⟩ | ⟨rfl, q3, q15⟩
    swap
    · exact .done ⟨rfl, rfl, forward, kept, .inr ⟨rfl, true, true, q3, q15, fun _ => rfl,
        fun _ => rfl⟩⟩
    have code' := code .initData
    rw [u2] at q2
    rw [u6] at q6
    have last : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 coins.length := by
      rw [← left, Nat.add_zero, BitVec.ofNat_add]
    have segwit : ¬seg' = true → ¬UsesSegwit tx coins := fun off ⟨j, jlt, any, other⟩ =>
      off (seen'.segwit j (by omega) jlt any other)
    have taproot : ¬tap' = true → ¬UsesTaproot tx coins := fun off ⟨j, jlt, any, shape⟩ =>
      off (seen'.taproot j (by omega) jlt any shape)
    x_run code' 361 406 539
    rw [ite_eq_left last]
    x_run code' 361 406 539
    rw [lowEither low]
    refine leads_branch (fun none => ?_) fun some => ?_
    · have off : seg' = false ∧ tap' = false := by
        cases seg' <;> cases tap' <;> first | exact ⟨rfl, rfl⟩ | exact absurd none (by decide)
      refine .done ⟨rfl, rfl, by x_fact, keeps_after (by dsimp only; x_keeps) kept,
        .inl ⟨rfl, segwit (off.1 ▸ Bool.false_ne_true), taproot (off.2 ▸ Bool.false_ne_true)⟩⟩
    x_run code' 361 406 539
    refine .done ⟨rfl, rfl, by x_fact, keeps_after (by dsimp only; x_keeps) kept,
      .inr ⟨rfl, seg', tap', ?_, ?_, fun uses => ?_, fun uses => ?_⟩⟩
    · simp only [↓readPut]
      exact lowFirst low seg'
    · simp only [↓readPut]
      exact lowFlag tap'
    · cases seg' with
      | true => rfl
      | false => exact absurd uses (segwit Bool.false_ne_true)
    · cases tap' with
      | true => rfl
      | false => exact absurd uses (taproot Bool.false_ne_true)
  | succ k ih =>
    refine (scanRound code site (by omega) seen df u0 u1 u13 u15 low).bind ?_
    rintro ⟨pc, q, g', m, fs'⟩ ⟨same, rfl, forward, kept, after⟩
    dsimp only at same forward kept after
    subst m
    rcases after with ⟨rfl, q0, q1, q2, q6, seg', tap', q13, q15, seen'⟩ | ⟨rfl, q3, q15⟩
    swap
    · exact .done ⟨rfl, rfl, forward, kept, .inr ⟨rfl, true, true, q3, q15, fun _ => rfl,
        fun _ => rfl⟩⟩
    have code' := code .initData
    rw [u0] at q0
    rw [u1] at q1
    rw [u2] at q2
    rw [u6] at q6
    have few := site.few
    have more : BitVec.ofNat 64 i + 1#64 ≠ BitVec.ofNat 64 coins.length := by
      intro same
      have := congrArg BitVec.toNat (show BitVec.ofNat 64 (i + 1) = BitVec.ofNat 64 coins.length by
        rw [BitVec.ofNat_add]; exact same)
      rw [toNat_small (by omega), toNat_small (by omega)] at this
      omega
    x_run code' 361 406 539
    rw [ite_eq_right more]
    refine (ih (i := i + 1) (seg := seg') (tap := tap') (u := _) (left := by omega)
      (seen := seen') (site := ?_) (df := ?_) (u0 := ?_) (u1 := ?_) (u2 := ?_) (u6 := ?_)
      (u13 := ?_) (u15 := ?_)).mono fun t h => ?_
    rotate_right
    · obtain ⟨same, tls, forward', kept', exit⟩ := h
      exact ⟨same, tls, forward', keeps_after kept' (keeps_after (by x_keeps) kept), exit⟩
    all_goals (try simp only [↓readPut])
    all_goals first
      | exact forward
      | exact site
      | exact q6
      | exact q13
      | exact q15
      | (rw [Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_assoc]; rfl)
      | rw [Nat.mul_succ, BitVec.ofNat_add]
      | rw [BitVec.ofNat_add]

/-- The loop of `Init` over the inputs, from its first pass. It ends at the code
that computes the hashes, with a flag for each kind that an input needs, or at
the exit if no input needs a hash. -/
theorem leads_inputScan (code : Linked p CoreInitAMD64.image heap)
    (outputs : OutputsAt (user p) H b outs heap)
    (same : outs.map Prod.fst = coins.map (·.output.scriptPubKey.code.val))
    (witness : ∀ i < coins.length,
      StackAt (user p) (w0 + BitVec.ofNat 64 (104 * i)) (tx.inputWitness i) heap)
    (object : Owned (reads p) (writes p) 8 (u 12, 296))
    (ready : readLE heap (u 12 + 288#64) 1 = 1#64) (some : 0 < coins.length)
    (few : coins.length < 2 ^ 31) (df : Forward u) (u0 : u 0 = w0) (u1 : u 1 = b + 8#64)
    (u2 : u 2 = 0#64) (u6 : u 6 = BitVec.ofNat 64 coins.length) (u13 : u 13 = 0#64)
    (low : (u 15).setWidth 8 = 0#8) :
    Leads p lib ⟨coreAMD64InitDataBase + 361#64, u, g, heap, fs⟩ fun t =>
      t.mem = heap ∧ t.fsBase = fs ∧ Forward t.regs ∧ Keeps [4, 5, 12] t.regs u ∧
        ScanExit tx coins t.pc t.regs := by
  refine scanLoop (i := 0) (k := coins.length - 1) (seg := false) (tap := false) (z := u 15)
    code ⟨outputs, same, witness, object, ready, few⟩ (by omega)
    ⟨fun j lt => absurd lt (Nat.not_lt_zero j), fun j lt => absurd lt (Nat.not_lt_zero j),
      fun h => Bool.false_ne_true h.1⟩
    df ?_ ?_ u2 u6 u13 rfl low
  · rw [u0, Nat.mul_zero, BitVec.add_zero]
  · rw [u1, Nat.mul_zero, BitVec.add_zero]

end BtcLean.Impl.ISA.X86.Chain
