import BtcLean.Impl.ISA.BlockImages.CoreInitRV64
import BtcLean.Impl.ISA.RV64.Chain.Objects.TxAt
import BtcLean.Impl.ISA.RV64.Chain.Reached
import BtcLean.Impl.ISA.RV64.Chain.Scripts.Init.SpentScripts
import BtcLean.Impl.ISA.RV64.Chain.Scripts.Init.SpentScripts
import BtcLean.Impl.ISA.RV64.Chain.Scripts.PreparesData
import BtcLean.Impl.ISA.RV64.WideServices

/-!
  # The loop of `Init` over the inputs in Core on RV64

  `Init` looks at every input with a witness to find which of the hashes are
  needed. It stops early if both kinds are needed.

  Checked claims:
  * `leads_inputScan`: the loop leaves at a place that computes every hash that the
    transaction uses.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Impl.ISA.BlockImages hiding coreRV64InitDataBase
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {b w0 : Word} {heap : Memory}
  {u : Nat → Word} {tx : Tx} {coins : List Coin} {outs : List (List UInt8 × Word)} {i k : Nat}
  {seg tap : Bool}

/-- The places where the loop can leave, with what the flags say there. A0 to
`+462` computes the BIP143 hashes, `+292` only the BIP341 hashes and `+378`
nothing. -/
def ScanExit (tx : Tx) (coins : List Coin) (pc : Word) (q : Nat → Word) : Prop :=
  pc = coreRV64InitDataBase + 462#64 ∧ (UsesTaproot tx coins → q 21 ≠ 0#64) ∨
    pc = coreRV64InitDataBase + 292#64 ∧ ¬UsesSegwit tx coins ∧ q 21 ≠ 0#64 ∨
      pc = coreRV64InitDataBase + 378#64 ∧ ¬UsesSegwit tx coins ∧ ¬UsesTaproot tx coins

/-- The register of a flag. -/
private abbrev flag (on : Bool) : Word := if on then 1#64 else 0#64

/-- The registers that the loop does not change. -/
private abbrev still : List Nat := [2, 3, 4, 9, 10, 16, 17, 19, 20, 25, 26, 27]

/-- The flags after the first `i` inputs. -/
private structure Seen (tx : Tx) (coins : List Coin) (i : Nat) (seg tap : Bool) : Prop where
  segwit : ∀ j < i, ∀ lt : j < coins.length, tx.inputWitness j ≠ [] →
    ¬TaprootShape coins[j].output.scriptPubKey.code.val → seg = true
  taproot : ∀ j < i, ∀ lt : j < coins.length, tx.inputWitness j ≠ [] →
    TaprootShape coins[j].output.scriptPubKey.code.val → tap = true
  one : ¬(seg = true ∧ tap = true)

/-- What the loop reads for the inputs. -/
private structure Ready (p : Permissions) (H : Heap (Data p)) (b w0 this : Word) (tx : Tx)
    (coins : List Coin) (outs : List (List UInt8 × Word)) (m : Memory) : Prop where
  outputs : OutputsAt p H b outs m
  same : outs.map Prod.fst = coins.map (·.output.scriptPubKey.code.val)
  witness : ∀ i < coins.length, StackAt p (w0 + BitVec.ofNat 64 (104 * i)) (tx.inputWitness i) m
  object : Owned p.readable p.writable 8 (this, 296)
  ready : readLE m (this + 288#64) 1 = 1#64
  few : coins.length < 2 ^ 31

/-- A signed load of a number of 32 bits. -/
private theorem signed_field {x : Nat} (small : x < 2 ^ 32) :
    ((BitVec.ofNat 32 x).signExtend 64).toNat =
      if x < 2 ^ 31 then x else x + (2 ^ 64 - 2 ^ 32) := by
  have low : (BitVec.ofNat 32 x).toNat = x := toNat_small32 small
  rw [BitVec.toNat_signExtend, BitVec.toNat_setWidth, low, BitVec.msb_eq_decide, low,
    Nat.mod_eq_of_lt (by omega)]
  split <;> rename_i h <;> simp only [decide_eq_true_eq] at h
  · rw [ite_eq_right (by omega)]
  · rw [ite_eq_left (by omega)]
    rfl

set_option maxRecDepth 65536 in
/-- One input: the loop goes to the next one, or it leaves with both flags. -/
private theorem scanRound (code : Linked p CoreInitRV64.image heap)
    (site : Ready p H b w0 (u 9) tx coins outs heap) (lt : i < coins.length)
    (seen : Seen tx coins i seg tap) (u12 : u 12 = b + BitVec.ofNat 64 (40 * i) + 8#64)
    (u14 : u 14 = BitVec.ofNat 64 i) (u15 : u 15 = w0 + BitVec.ofNat 64 (104 * i))
    (u16 : u 16 = 28#64) (u17 : u 17 = 63#64) (u18 : u 18 = flag seg)
    (u21 : u 21 = flag tap) :
    Leads p lib ⟨coreRV64InitDataBase + 236#64, u, heap⟩ fun t =>
      t.mem = heap ∧ Keeps still t.regs u ∧
        (t.pc = coreRV64InitDataBase + 270#64 ∧ t.regs 12 = u 12 ∧ t.regs 14 = u 14 ∧
            t.regs 15 = u 15 ∧
            (∃ seg' tap', t.regs 18 = flag seg' ∧ t.regs 21 = flag tap' ∧
              Seen tx coins (i + 1) seg' tap') ∨
          t.pc = coreRV64InitDataBase + 462#64 ∧ t.regs 21 = 1#64) := by
  have code' := code .initData
  have object := site.object
  have ready := site.ready
  obtain ⟨header, c, first, last, room, -⟩ := site.witness i lt
  have headerShown := header.shown
  have length : tx.inputWitness i = [] ↔
      c = c + BitVec.ofNat 64 (24 * (tx.inputWitness i).length) := by
    constructor
    · intro none
      rw [none]
      exact (BitVec.add_zero c).symm
    · intro same
      by_contra some
      have pos := List.length_pos_iff.mpr some
      refine offsets_apart (a := c) (i := 0) (j := 24 * (tx.inputWitness i).length)
        (by omega) (by omega) (by omega) ?_
      rw [BitVec.add_zero]
      exact same
  have count : outs.length = coins.length := by
    have := congrArg List.length site.same
    rwa [List.length_map, List.length_map] at this
  have row := site.outputs.rows i (count ▸ lt)
  have script : (outs[i]'(count ▸ lt)).1 = coins[i].output.scriptPubKey.code.val := by
    have := congrArg (·[i]?) site.same
    simp only [List.getElem?_map, List.getElem?_eq_getElem (count ▸ lt),
      List.getElem?_eq_getElem lt, Option.map_some, Option.some.injEq] at this
    exact this
  have short := site.outputs.script_short i (count ▸ lt)
  rw [script] at short
  have size := row.size
  rw [script] at size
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
  have next : ∀ (seg' tap' : Bool) (v : Nat → Word), Keeps still v u → v 12 = u 12 →
      v 14 = u 14 → v 15 = u 15 → v 18 = flag seg' → v 21 = flag tap' →
      Seen tx coins (i + 1) seg' tap' →
      Leads p lib ⟨coreRV64InitDataBase + 270#64, v, heap⟩ fun t =>
        t.mem = heap ∧ Keeps still t.regs u ∧
          (t.pc = coreRV64InitDataBase + 270#64 ∧ t.regs 12 = u 12 ∧ t.regs 14 = u 14 ∧
              t.regs 15 = u 15 ∧
              (∃ seg' tap', t.regs 18 = flag seg' ∧ t.regs 21 = flag tap' ∧
                Seen tx coins (i + 1) seg' tap') ∨
            t.pc = coreRV64InitDataBase + 462#64 ∧ t.regs 21 = 1#64) :=
    fun seg' tap' v kept v12 v14 v15 v18 v21 after =>
      .done ⟨rfl, kept, .inl ⟨rfl, v12, v14, v15, seg', tap', v18, v21, after⟩⟩
  have both : ∀ v : Nat → Word, Keeps still v u → v 21 = 1#64 →
      Leads p lib ⟨coreRV64InitDataBase + 462#64, v, heap⟩ fun t =>
        t.mem = heap ∧ Keeps still t.regs u ∧
          (t.pc = coreRV64InitDataBase + 270#64 ∧ t.regs 12 = u 12 ∧ t.regs 14 = u 14 ∧
              t.regs 15 = u 15 ∧
              (∃ seg' tap', t.regs 18 = flag seg' ∧ t.regs 21 = flag tap' ∧
                Seen tx coins (i + 1) seg' tap') ∨
            t.pc = coreRV64InitDataBase + 462#64 ∧ t.regs 21 = 1#64) :=
    fun v kept v21 => .done ⟨rfl, kept, .inr ⟨rfl, v21⟩⟩
  obtain ⟨e, end_, empty⟩ : ∃ e, readLE heap (w0 + (BitVec.ofNat 64 (104 * i) + 8#64)) 8 = e ∧
      (tx.inputWitness i = [] ↔ c = e) := by
    refine ⟨_, ?_, length⟩
    rw [← BitVec.add_assoc]
    exact last
  have count40 : 40 * outs.length ≤ largeLimit := site.outputs.small
  have limit : largeLimit = 268435456 := rfl
  have own := site.outputs.own
  have at_ : u 12 = b + BitVec.ofNat 64 (40 * i + 8) := by
    rw [u12, BitVec.add_assoc, BitVec.ofNat_add]
  have record : Shown p.readable 8 (b + BitVec.ofNat 64 (40 * i + 8), 32) := by
    have slice := owned_slice own (o := 40 * i + 8) (k := 32) (by omega)
    refine ⟨?_, slice.read⟩
    have word8 : b.toNat % 8 = 0 := own.aligned
    change (b + BitVec.ofNat 64 (40 * i + 8)).toNat % 8 = 0
    rw [BitVec.toNat_add, toNat_small (by omega)]
    omega
  obtain ⟨x, size', small, low, mid⟩ : ∃ x : Nat,
      readLE heap (b + (BitVec.ofNat 64 (40 * i) + 36#64)) 4 = BitVec.ofNat 64 x ∧ x < 2 ^ 32 ∧
        (x ≤ 28 ↔ coins[i].output.scriptPubKey.code.val.length ≤ 28) ∧
        (x = 63 ↔ coins[i].output.scriptPubKey.code.val.length = 34) := by
    refine ⟨if coins[i].output.scriptPubKey.code.val.length ≤ 28
      then coins[i].output.scriptPubKey.code.val.length
      else coins[i].output.scriptPubKey.code.val.length + 29, ?_,
      by split <;> omega, by split <;> omega, by split <;> omega⟩
    rw [show b + (BitVec.ofNat 64 (40 * i) + 36#64) =
        b + BitVec.ofNat 64 (40 * i + 8) + 28#64 by
          rw [BitVec.ofNat_add, ← BitVec.add_assoc, ← BitVec.add_assoc,
            BitVec.add_assoc (b + _)]
          rfl]
    exact size
  clear size length last
  have h32 : (BitVec.ofNat 64 x).setWidth 32 = BitVec.ofNat 32 x := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, toNat_small (by omega), toNat_small32 small]
    exact Nat.mod_eq_of_lt small
  have data : coins[i].output.scriptPubKey.code.val.length = 34 → ∃ (y : UInt8) (d : Word),
      readLE heap (b + (BitVec.ofNat 64 (40 * i) + 8#64)) 8 = d ∧
        Owned p.readable p.writable 1 (d, 1) ∧ readLE heap d 1 = y.toBitVec.setWidth 64 ∧
          (TaprootShape coins[i].output.scriptPubKey.code.val ↔ y = 0x51) := by
    intro long34
    have outsLong : ¬(outs[i]'(count ▸ lt)).1.length ≤ 28 := by
      rw [script]
      omega
    have far : 28 < (outs[i]'(count ▸ lt)).1.length := by omega
    obtain ⟨pointer, text⟩ : readLE heap (b + (BitVec.ofNat 64 (40 * i) + 8#64)) 8 =
          (outs[i]'(count ▸ lt)).2 ∧
        Owned p.readable p.writable 1
          ((outs[i]'(count ▸ lt)).2, (outs[i]'(count ▸ lt)).1.length) := by
      rcases row.place with ⟨inline, -⟩ | ⟨-, pointer, own, -⟩
      · exact absurd inline outsLong
      · exact ⟨by rw [← BitVec.add_assoc, BitVec.add_assoc b, ← BitVec.ofNat_add]; exact pointer,
          own⟩
    have start : Owned p.readable p.writable 1 ((outs[i]'(count ▸ lt)).2, 1) := by
      have slice := owned_slice text (o := 0) (k := 1) (by omega)
      rwa [BitVec.add_zero] at slice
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
    exact ⟨y, _, pointer, start, byte, shaped⟩
  rv_run code' 270 268 416 444 458 462 704 710 714 726
  cases seg with
  | false =>
    rw [ite_eq_left (show flag false = 0#64 from rfl)]
    rv_run code' 270 268 416 444 458 462 704 710 714 726
    refine leads_branch (fun null => ?_) fun some => ?_
    · have none : tx.inputWitness i = [] := empty.mpr null
      refine next false tap _ (by rv_keeps) (by rv_fact) (by rv_fact) (by rv_fact)
        (by rv_fact) (by rv_fact) (grown _ _ id id (fun h => absurd none h)
          (fun h => absurd none h) (by simp))
    have nonempty : tx.inputWitness i ≠ [] := fun none => some (empty.mp none)
    rv_run code' 270 268 416 444 458 462 704 710 714 726
    rv_run code' 270 268 416 444 458 462 704 710 714 726
    rw [h32]
    have other : ¬TaprootShape coins[i].output.scriptPubKey.code.val → ∀ v : Nat → Word,
        Keeps still v u → v 12 = u 12 → v 14 = u 14 → v 15 = u 15 → v 13 = 1#64 →
        v 18 = flag false → v 21 = flag tap →
        Leads p lib ⟨coreRV64InitDataBase + 704#64, v, heap⟩ fun t =>
          t.mem = heap ∧ Keeps still t.regs u ∧
            (t.pc = coreRV64InitDataBase + 270#64 ∧ t.regs 12 = u 12 ∧ t.regs 14 = u 14 ∧
                t.regs 15 = u 15 ∧
                (∃ seg' tap', t.regs 18 = flag seg' ∧ t.regs 21 = flag tap' ∧
                  Seen tx coins (i + 1) seg' tap') ∨
              t.pc = coreRV64InitDataBase + 462#64 ∧ t.regs 21 = 1#64) := by
      intro plain v kept v12 v14 v15 v13 v18 v21
      clear u16 u17
      rv_run code' 270 268 416 444 458 462 704 710 714 726
      cases tap with
      | true =>
        rw [ite_eq_right (show ¬flag true = 0#64 by decide)]
        exact both _ (by rv_keeps) (by exact v21)
      | false =>
        rw [ite_eq_left (show flag false = 0#64 from rfl)]
        rv_run code' 270 268 416 444 458 462 704 710 714 726
        rv_run code' 270 268 416 444 458 462 704 710 714 726
        refine next true false _ (by rv_keeps) (by rv_fact) (by rv_fact) (by rv_fact)
          rfl (by rv_fact) (grown _ _ (fun _ => rfl) id (fun _ _ => rfl)
            (fun _ shape => absurd shape plain) (by simp))
    refine leads_branch (fun short' => ?_) fun long => ?_
    · clear u16 u17
      rw [signed_field small] at short'
      have short' : x ≤ 28 := by
        split at short' <;> omega
      have plain : ¬TaprootShape coins[i].output.scriptPubKey.code.val := fun shape => by
        have := low.mp short'
        have := shape.1
        omega
      exact other plain _ (by rv_keeps) (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact)
        (by rv_fact) (by rv_fact)
    have big : ¬x ≤ 28 := fun le => long (by
      rw [signed_field small, ite_eq_left (by omega)]
      exact le)
    rv_run code' 270 268 416 444 458 462 704 710 714 726
    refine leads_branch (fun same => ?_) fun differ => ?_
    rotate_left
    · clear u16 u17
      have not63 : x ≠ 63 := fun eq => differ (by
        rw [eq]
        decide)
      have plain : ¬TaprootShape coins[i].output.scriptPubKey.code.val := fun shape =>
        not63 (mid.mpr shape.1)
      exact other plain _ (by rv_keeps) (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact)
        (by rv_fact) (by rv_fact)
    have is63 : x = 63 := by
      have := congrArg BitVec.toNat same
      rw [signed_field small] at this
      change _ = 63 at this
      split at this <;> omega
    have long34 := mid.mp is63
    obtain ⟨y, d, pointer, start, byte, shaped⟩ := data long34
    clear u16 u17
    rv_run code' 270 268 416 444 458 462 704 710 714 726
    refine leads_branch (fun is51 => ?_) fun not51 => ?_
    · have shape : TaprootShape coins[i].output.scriptPubKey.code.val := by
        refine shaped.mpr (UInt8.toBitVec_inj.mp (BitVec.eq_of_toNat_eq ?_))
        have := congrArg BitVec.toNat is51
        rw [BitVec.toNat_setWidth_of_le (by decide)] at this
        exact this
      rv_run code' 270 268 416 444 458 462 704 710 714 726
      rv_run code' 270 268 416 444 458 462 704 710 714 726
      refine next false true _ (by rv_keeps) (by rv_fact) (by rv_fact) (by rv_fact)
        (by rv_fact) rfl (grown _ _ (fun h => absurd h Bool.false_ne_true) (fun _ => rfl)
          (fun _ other => absurd shape other) (fun _ _ => rfl) (by simp))
    have plain : ¬TaprootShape coins[i].output.scriptPubKey.code.val := fun shape => not51 (by
      rw [shaped.mp shape]
      decide)
    rv_run code' 270 268 416 444 458 462 704 710 714 726
    cases tap with
    | true =>
      rw [ite_eq_right (show ¬flag true = 0#64 by decide)]
      exact both _ (by rv_keeps) (by simp only [↓readPut]; rfl)
    | false =>
      rw [ite_eq_left (show flag false = 0#64 from rfl)]
      rv_run code' 270 268 416 444 458 462 704 710 714 726
      refine next true false _ (by rv_keeps) (by rv_fact) (by rv_fact) (by rv_fact)
        rfl (by rv_fact) (grown _ _ (fun _ => rfl) id (fun _ _ => rfl)
          (fun _ shape => absurd shape plain) (by simp))
  | true =>
    have only : tap = false := by
      cases tap with
      | false => rfl
      | true => exact absurd ⟨rfl, rfl⟩ seen.one
    subst only
    rw [ite_eq_right (show ¬flag true = 0#64 by decide)]
    rv_run code' 270 268 416 444 458 462 704 710 714 726
    rv_run code' 270 268 416 444 458 462 704 710 714 726
    refine leads_branch (fun null => ?_) fun some => ?_
    · have none : tx.inputWitness i = [] := empty.mpr null.symm
      refine next true false _ (by rv_keeps) (by rv_fact) (by rv_fact) (by rv_fact)
        (by rv_fact) (by rv_fact) (grown _ _ id id (fun h => absurd none h)
          (fun h => absurd none h) (by simp))
    have nonempty : tx.inputWitness i ≠ [] := fun none => some (empty.mp none).symm
    rv_run code' 270 268 416 444 458 462 704 710 714 726
    rv_run code' 270 268 416 444 458 462 704 710 714 726
    rw [h32]
    have other : ¬TaprootShape coins[i].output.scriptPubKey.code.val → ∀ v : Nat → Word,
        Keeps still v u → v 12 = u 12 → v 14 = u 14 → v 15 = u 15 → v 13 = 1#64 →
        v 21 = flag false →
        Leads p lib ⟨coreRV64InitDataBase + 268#64, v, heap⟩ fun t =>
          t.mem = heap ∧ Keeps still t.regs u ∧
            (t.pc = coreRV64InitDataBase + 270#64 ∧ t.regs 12 = u 12 ∧ t.regs 14 = u 14 ∧
                t.regs 15 = u 15 ∧
                (∃ seg' tap', t.regs 18 = flag seg' ∧ t.regs 21 = flag tap' ∧
                  Seen tx coins (i + 1) seg' tap') ∨
              t.pc = coreRV64InitDataBase + 462#64 ∧ t.regs 21 = 1#64) := by
      intro plain v kept v12 v14 v15 v13 v21
      clear u16 u17
      rv_run code' 270 268 416 444 458 462 704 710 714 726
      refine next true false _ (by rv_keeps) (by rv_fact) (by rv_fact) (by rv_fact)
        rfl (by rv_fact) (grown _ _ id (fun h => absurd h Bool.false_ne_true)
          (fun _ _ => rfl) (fun _ shape => absurd shape plain) (by simp))
    refine leads_branch (fun short' => ?_) fun long => ?_
    · rw [signed_field small] at short'
      have short' : x ≤ 28 := by
        split at short' <;> omega
      have plain : ¬TaprootShape coins[i].output.scriptPubKey.code.val := fun shape => by
        have := low.mp short'
        have := shape.1
        omega
      clear u16 u17
      exact other plain _ (by rv_keeps) (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact)
        (by rv_fact)
    have big : ¬x ≤ 28 := fun le => long (by
      rw [signed_field small, ite_eq_left (by omega)]
      exact le)
    rv_run code' 270 268 416 444 458 462 704 710 714 726
    refine leads_branch (fun same => ?_) fun differ => ?_
    rotate_left
    · have not63 : x ≠ 63 := fun eq => differ (by
        rw [eq]
        decide)
      have plain : ¬TaprootShape coins[i].output.scriptPubKey.code.val := fun shape =>
        not63 (mid.mpr shape.1)
      clear u16 u17
      exact other plain _ (by rv_keeps) (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact)
        (by rv_fact)
    have is63 : x = 63 := by
      have := congrArg BitVec.toNat same
      rw [signed_field small] at this
      change _ = 63 at this
      split at this <;> omega
    have long34 := mid.mp is63
    obtain ⟨y, d, pointer, start, byte, shaped⟩ := data long34
    rv_run code' 270 268 416 444 458 462 704 710 714 726
    refine leads_branch (fun is51 => ?_) fun not51 => ?_
    · clear u16 u17
      rv_run code' 270 268 416 444 458 462 704 710 714 726
      rv_run code' 270 268 416 444 458 462 704 710 714 726
      exact both _ (by rv_keeps) (by simp only [↓readPut]; rfl)
    have plain : ¬TaprootShape coins[i].output.scriptPubKey.code.val := fun shape => not51 (by
      rw [shaped.mp shape]
      decide)
    clear u16 u17
    rv_run code' 270 268 416 444 458 462 704 710 714 726
    rv_run code' 270 268 416 444 458 462 704 710 714 726
    refine next true false _ (by rv_keeps) (by rv_fact) (by rv_fact) (by rv_fact)
      rfl (by rv_fact) (grown _ _ id (fun h => absurd h Bool.false_ne_true)
        (fun _ _ => rfl) (fun _ shape => absurd shape plain) (by simp))

private theorem scanLoop (code : Linked p CoreInitRV64.image heap)
    (site : Ready p H b w0 (u 9) tx coins outs heap) (left : i + k + 1 = coins.length)
    (seen : Seen tx coins i seg tap) (u10 : u 10 = BitVec.ofNat 64 coins.length)
    (u12 : u 12 = b + BitVec.ofNat 64 (40 * i) + 8#64)
    (u14 : u 14 = BitVec.ofNat 64 i) (u15 : u 15 = w0 + BitVec.ofNat 64 (104 * i))
    (u16 : u 16 = 28#64) (u17 : u 17 = 63#64) (u18 : u 18 = flag seg)
    (u21 : u 21 = flag tap) :
    Leads p lib ⟨coreRV64InitDataBase + 236#64, u, heap⟩ fun t =>
      t.mem = heap ∧ Keeps [2, 3, 4, 9, 19, 20, 25, 26, 27] t.regs u ∧
        ScanExit tx coins t.pc t.regs := by
  induction k generalizing i seg tap u with
  | zero =>
    refine (scanRound code site (by omega) seen u12 u14 u15 u16 u17 u18 u21).bind ?_
    rintro ⟨pc, q, m⟩ ⟨same, kept, after⟩
    dsimp only at same kept after
    subst m
    rcases after with ⟨rfl, q12, q14, q15, seg', tap', q18, q21, seen'⟩ | ⟨rfl, q21⟩
    swap
    · exact .done ⟨rfl, fun j mem =>
          kept j ((show [2, 3, 4, 9, 19, 20, 25, 26, 27] ⊆ still by decide) mem),
        .inl ⟨rfl, fun _ => by dsimp only; rw [q21]; decide⟩⟩
    have code' := code .initData
    have q10 : q 10 = u 10 := kept 10 (by decide)
    rw [u10] at q10
    rw [u14] at q14
    have last : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 coins.length := by
      rw [← left, Nat.add_zero, BitVec.ofNat_add]
    have segwit : ¬seg' = true → ¬UsesSegwit tx coins := fun off ⟨j, jlt, any, other⟩ =>
      off (seen'.segwit j (by omega) jlt any other)
    have taproot : ¬tap' = true → ¬UsesTaproot tx coins := fun off ⟨j, jlt, any, shape⟩ =>
      off (seen'.taproot j (by omega) jlt any shape)
    have rest : Keeps [2, 3, 4, 9, 19, 20, 25, 26, 27] q u := fun j mem =>
      kept j ((show [2, 3, 4, 9, 19, 20, 25, 26, 27] ⊆ still by decide) mem)
    rv_run code' 270 284 378 292 462
    rw [ite_eq_left last]
    rv_run code' 270 284 378 292 462
    cases seg' with
    | true =>
      rw [ite_eq_right (show ¬flag true = 0#64 by decide)]
      refine .done ⟨rfl, keeps_after (by dsimp only; rv_keeps) rest, .inl ⟨rfl, fun uses => ?_⟩⟩
      cases tap' with
      | false => exact absurd uses (taproot Bool.false_ne_true)
      | true =>
        dsimp only
        simp only [↓readPut]
        decide
    | false =>
      rw [ite_eq_left (show flag false = 0#64 from rfl)]
      rv_run code' 270 284 378 292 462
      cases tap' with
      | false =>
        rw [ite_eq_left (show flag false = 0#64 from rfl)]
        exact .done ⟨rfl, keeps_after (by dsimp only; rv_keeps) rest, .inr (.inr ⟨rfl,
          segwit Bool.false_ne_true, taproot Bool.false_ne_true⟩)⟩
      | true =>
        rw [ite_eq_right (show ¬flag true = 0#64 by decide)]
        refine .done ⟨rfl, keeps_after (by dsimp only; rv_keeps) rest, .inr (.inl ⟨rfl,
          segwit Bool.false_ne_true, ?_⟩)⟩
        dsimp only
        simp only [↓readPut]
        decide
  | succ k ih =>
    refine (scanRound code site (by omega) seen u12 u14 u15 u16 u17 u18 u21).bind ?_
    rintro ⟨pc, q, m⟩ ⟨same, kept, after⟩
    dsimp only at same kept after
    subst m
    rcases after with ⟨rfl, q12, q14, q15, seg', tap', q18, q21, seen'⟩ | ⟨rfl, q21⟩
    swap
    · exact .done ⟨rfl, fun j mem =>
          kept j ((show [2, 3, 4, 9, 19, 20, 25, 26, 27] ⊆ still by decide) mem),
        .inl ⟨rfl, fun _ => by dsimp only; rw [q21]; decide⟩⟩
    have code' := code .initData
    have q10 : q 10 = u 10 := kept 10 (by decide)
    rw [u10] at q10
    rw [u14] at q14
    rw [u12] at q12
    rw [u15] at q15
    have few := site.few
    have more : BitVec.ofNat 64 i + 1#64 ≠ BitVec.ofNat 64 coins.length := by
      intro same
      have := congrArg BitVec.toNat (show BitVec.ofNat 64 (i + 1) = BitVec.ofNat 64 coins.length by
        rw [BitVec.ofNat_add]; exact same)
      rw [toNat_small (by omega), toNat_small (by omega)] at this
      omega
    rv_run code' 236 270 284
    rw [ite_eq_right more]
    refine (ih (i := i + 1) (seg := seg') (tap := tap') (left := by omega) (seen := seen')
      (u := _) (site := ?_) (u10 := ?_) (u12 := ?_) (u14 := ?_) (u15 := ?_) (u16 := ?_)
      (u17 := ?_) (u18 := ?_) (u21 := ?_)).mono fun t h => ?_
    rotate_right
    · obtain ⟨same, kept', exit⟩ := h
      exact ⟨same, keeps_after kept' (keeps_after (by rv_keeps) fun j mem =>
        kept j ((show [2, 3, 4, 9, 19, 20, 25, 26, 27] ⊆ still by decide) mem)), exit⟩
    · have keep9 : q 9 = u 9 := kept 9 (by decide)
      simp only [↓readPut]
      exact site
    · simp only [↓readPut]
    · simp only [↓readPut]
      rw [Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_assoc]
      rfl
    · simp only [↓readPut]
      rw [BitVec.ofNat_add]
    · simp only [↓readPut]
      rw [Nat.mul_succ, BitVec.ofNat_add]
    · simp only [↓readPut]
    · simp only [↓readPut]
    · simp only [↓readPut]
    · simp only [↓readPut]

/-- The loop of `Init` over the inputs, from its first pass. It ends at code that
computes the BIP143 hashes if an input needs them, and the BIP341 hashes if an
input needs those. -/
theorem leads_inputScan (code : Linked p CoreInitRV64.image heap)
    (outputs : OutputsAt p H b outs heap)
    (same : outs.map Prod.fst = coins.map (·.output.scriptPubKey.code.val))
    (witness : ∀ i < coins.length,
      StackAt p (w0 + BitVec.ofNat 64 (104 * i)) (tx.inputWitness i) heap)
    (object : Owned p.readable p.writable 8 (u 9, 296))
    (ready : readLE heap (u 9 + 288#64) 1 = 1#64) (some : 0 < coins.length)
    (few : coins.length < 2 ^ 31) (u10 : u 10 = BitVec.ofNat 64 coins.length)
    (u12 : u 12 = b + 8#64) (u14 : u 14 = 0#64) (u15 : u 15 = w0) (u16 : u 16 = 28#64)
    (u17 : u 17 = 63#64) (u18 : u 18 = 0#64) (u21 : u 21 = 0#64) :
    Leads p lib ⟨coreRV64InitDataBase + 236#64, u, heap⟩ fun t =>
      t.mem = heap ∧ Keeps [2, 3, 4, 9, 19, 20, 25, 26, 27] t.regs u ∧
        ScanExit tx coins t.pc t.regs := by
  refine scanLoop (i := 0) (k := coins.length - 1) (seg := false) (tap := false) code
    ⟨outputs, same, witness, object, ready, few⟩ (by omega)
    ⟨fun j lt => absurd lt (Nat.not_lt_zero j), fun j lt => absurd lt (Nat.not_lt_zero j),
      fun h => Bool.false_ne_true h.1⟩
    u10 ?_ u14 ?_ u16 u17 u18 u21
  · rw [u12, Nat.mul_zero, BitVec.add_zero]
  · rw [u15, Nat.mul_zero, BitVec.add_zero]

end BtcLean.Impl.ISA.RV64.Chain
