import BtcLean.Impl.ISA.RV64.Chain.OutsideCalls
import BtcLean.Impl.ISA.RV64.Chain.Scripts.ScriptKey
import BtcLean.Impl.ISA.RV64.Chain.Scripts.ScriptTable

/-!
# The lookup in the script cache

The function looks for the key of the transaction at eight entries of the table. The eight places
come from the eight words of the key.

Checked claims:

* `leads_scriptLookup`: the function goes to the return only if the table holds the key.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (Flags)
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {V : CoinView p H}
  {K : ScriptCaches p H} {r : Nat → Word} {cell table marks : Word} {flags : Flags} {tx : Tx}
  {utxos : UtxoSet} {coins : List Coin} {F : List (Word × Nat)} {m : Memory}
  {entries : List (List UInt8)} {key : List UInt8}

/-- The place that a word of the key gives. -/
private def slot (x : Word) (n : Nat) : Word := (x * BitVec.ofNat 64 n) >>> 32

private theorem picked {x : Word} {n : Nat} (word : x.toNat < 2 ^ 32) (small : n < 2 ^ 32)
    (some : 0 < n) : ∃ i < n, slot x n = BitVec.ofNat 64 i ∧ (slot x n).toNat < 2 ^ 32 := by
  have product : x.toNat * n < 2 ^ 32 * n := Nat.mul_lt_mul_of_pos_right word some
  have wide : x.toNat * n < 2 ^ 64 := Nat.lt_of_lt_of_le product
    (Nat.mul_le_mul_left _ (Nat.le_of_lt small))
  have value : (slot x n).toNat = x.toNat * n / 2 ^ 32 := by
    rw [slot, BitVec.toNat_ushiftRight, BitVec.toNat_mul, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_trans small (by decide)), Nat.mod_eq_of_lt wide,
      Nat.shiftRight_eq_div_pow]
  have below : x.toNat * n / 2 ^ 32 < n := Nat.div_lt_of_lt_mul product
  refine ⟨_, below, BitVec.eq_of_toNat_eq ?_, by omega⟩
  rw [value, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

private theorem low_half {a b : Word} (word : a.toNat < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.setWidth 32
      ((a &&& 18446744073709551615#64 >>> 32 ||| b <<< 32) >>> 0)) = a := by
  have : a < 4294967296#64 := BitVec.lt_def.mpr word
  bv_decide

private theorem high_half {a b : Word} (one : a.toNat < 2 ^ 32) (two : b.toNat < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.setWidth 32
      ((a &&& 18446744073709551615#64 >>> 32 ||| b <<< 32) >>> 32)) = b := by
  have : a < 4294967296#64 := BitVec.lt_def.mpr one
  have : b < 4294967296#64 := BitVec.lt_def.mpr two
  bv_decide

private theorem same_bytes {a b : Word} {x y : List UInt8} {m : Memory} (one : Spells a x m)
    (two : Spells b y m) (first : x.length = 32) (second : y.length = 32)
    (same : Copy m m a b 32) : x = y :=
  List.ext_getElem (first.trans second.symm) fun i lt lt' => by
    have eq : m (a + word i) = m (b + word i) := same i (first ▸ lt)
    exact UInt8.toBitVec_inj.mp (((one i lt).symm.trans eq).trans (two i lt'))

private theorem low_word (i : Nat) :
    BitVec.setWidth 32 (BitVec.signExtend 64 (BitVec.setWidth 32 (BitVec.ofNat 64 i))) =
      BitVec.ofNat 32 i := by
  rw [show BitVec.setWidth 32 (BitVec.ofNat 64 i) = BitVec.ofNat 32 i by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega]
  generalize BitVec.ofNat 32 i = x
  bv_decide

private theorem address {i : Nat} (small : i < 2 ^ 32) :
    BitVec.signExtend 64 (BitVec.setWidth 32 (BitVec.ofNat 64 i)) <<< 32 >>> 27 =
      BitVec.ofNat 64 (32 * i) := by
  have : BitVec.ofNat 64 i < 4294967296#64 := by
    rw [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact small
  rw [Nat.mul_comm, BitVec.ofNat_mul, show BitVec.ofNat 64 32 = 32#64 from rfl]
  generalize BitVec.ofNat 64 i = x at this ⊢
  bv_decide

private theorem row_part {table : Word} {i n : Nat} (inside : i < n) :
    Part (table + BitVec.ofNat 64 (32 * i), 32) (table, 32 * n) := fun x hit => by
  obtain ⟨j, lt, rfl⟩ := Hits.offset hit
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact hits_offset (by omega)

/-- The function has looked up the key. It goes on to return true, or it checks the scripts. -/
def AtLookup (p : Permissions) (lib : Library) (cell : Word) (r : Nat → Word) (flags : Flags)
    (entries : List (List UInt8)) (key : List UInt8) (m : Memory) (out : State) : Prop :=
  ScriptRegs r out.regs ∧ Changes [(r 2 - 4848#64, 4848)] m out.mem ∧
    ScriptSaved p lib cell r flags out.mem ∧ Spells (r 2 - 608#64) key out.mem ∧
    readLE out.mem (r 2 - 728#64) 8 = r 2 - 384#64 ∧
      (out.pc = coreRV64CheckInputScriptsBase + 436#64 ∨
        out.pc = coreRV64CheckInputScriptsBase + 1732#64 ∧ key ∈ entries ∧
          ∃ i < entries.length, (out.regs 24).setWidth 32 = BitVec.ofNat 32 i)

set_option maxRecDepth 65536 in
private theorem leads_probe (site : ScriptSite (lib := lib) V K r flags tx utxos coins F m)
    (cover : lib.Covers (compareLibrary p))
    (cache : ScriptTable p r K.place table marks entries m) (long : key.length = 32) :
    ∀ k j, j + k = 8 → 0 < k → ∀ (v : Nat → Word) (mm : Memory), ScriptRegs r v →
      v 8 = r 2 - 608#64 → v 20 = table → v 21 = r 2 - 416#64 + BitVec.ofNat 64 (4 * j) →
      v 25 = r 2 - 384#64 → Changes [(r 2 - 4848#64, 4848)] m mm →
      ScriptSaved p lib cell r flags mm → Spells (r 2 - 608#64) key mm →
      readLE mm (r 2 - 728#64) 8 = r 2 - 384#64 →
      (∀ l < 8, ∃ i < entries.length,
        readLE mm (r 2 - 416#64 + BitVec.ofNat 64 (4 * l)) 4 = BitVec.ofNat 64 i) →
      Leads p lib ⟨coreRV64CheckInputScriptsBase + 398#64, v, mm⟩
        (AtLookup p lib cell r flags entries key m) := by
  intro k
  induction k with
  | zero => intro j _ positive; omega
  | succ k ih =>
    intro j sum _ v mm regs frame start pointer final changes saved text check rows
    have stack := site.stack
    have code := saved.code .checkInputScripts
    have keep := saved.host.keep
    obtain ⟨u2, u9, u18, u19, u22, u23, kept⟩ := id regs
    obtain ⟨i, inside, row⟩ := rows j (by omega)
    rv_run code
    have small : i < 2 ^ 32 := Nat.lt_trans inside cache.small
    have where_ : BitVec.signExtend 64 (BitVec.setWidth 32 (BitVec.ofNat 64 i)) <<< 32 >>> 27 +
        table = table + BitVec.ofNat 64 (32 * i) := by
      rw [address small, BitVec.add_comm]
    have entry : Shown p.readable 1 (table + BitVec.ofNat 64 (32 * i), 32) :=
      ⟨Nat.mod_one _, cache.rows.read.field (32 * i) 32 (by omega)⟩
    have frameShown : Shown p.readable 1 (r 2 - 608#64, 32) :=
      ⟨Nat.mod_one _, (span_at (x := r 2) (At.sub rfl) (At.sub rfl) rfl stack.read)⟩
    have gapStack : Apart (scriptStack r) (table + BitVec.ofNat 64 (32 * i), 32) :=
      apart_parts cache.away (fun _ h => h) (row_part inside)
    have callee : Apart (r 2 - 752#64 - 4096#64, 4096) (table + BitVec.ofNat 64 (32 * i), 32) :=
      apart_parts cache.away (by region) (row_part inside)
    have sub : r 2 + 18446744073709551008#64 = r 2 - 608#64 := by
      rw [BitVec.sub_eq_add_neg]; rfl
    rv_call leads_equalBytes cover (link := by rv_side) (stack := by rv_side)
      (size := by simp only [↓readPut]; rfl) (small := by decide)
      (left := by simp only [↓readPut, where_]; exact entry)
      (right := by simp only [↓readPut, sub]; exact frameShown)
      (one := by simp only [↓readPut, where_]; exact callee)
      (two := by simp only [↓readPut, sub]; region)
      with q heap written ⟨answer, -⟩
    have later : Changes [(r 2 - 752#64 - 4096#64, 4096)] mm heap := written
    have total : Changes [(r 2 - 4848#64, 4848)] m heap := by region
    have saved' : ScriptSaved p lib cell r flags heap :=
      saved.copied (frozen_inside later
        (List.forall_mem_singleton.mpr (by region)) stack.write)
        (changes_copy later (List.forall_mem_singleton.mpr (by region)))
        (changes_copy later (List.forall_mem_singleton.mpr (by region)))
        (changes_copy later (List.forall_mem_singleton.mpr (by region)))
        (changes_copy later (List.forall_mem_singleton.mpr (by region)))
        (changes_copy later (List.forall_mem_singleton.mpr (by region)))
    have text' : Spells (r 2 - 608#64) key heap :=
      spells_across text later long (by region)
    have check' : readLE heap (r 2 - 728#64) 8 = r 2 - 384#64 :=
      (read_copied (changes_copy later (List.forall_mem_singleton.mpr (by region)))).trans check
    by_cases hit : q 10 = 0#64
    · have found : key = entries[i] := by
        have gap : Apart (r 2 - 4848#64, 4848) (table + BitVec.ofNat 64 (32 * i), 32) :=
          apart_parts cache.away (by region) (row_part inside)
        have copy := answer.mp hit
        rw [where_, sub] at copy
        exact (same_bytes (spells_across (cache.text i inside) changes
          (cache.long _ (List.getElem_mem inside)) (by region)) text
          (cache.long _ (List.getElem_mem inside)) long copy).symm
      rv_run code
      refine .done ⟨?_, total, saved', text', check', .inr ⟨rfl, found ▸ List.getElem_mem inside,
        i, inside, ?_⟩⟩
      · exact regs.after (w := q) (by rv_keeps)
      · have value : q 24 = BitVec.signExtend 64 (BitVec.setWidth 32 (BitVec.ofNat 64 i)) := by
          rv_fact
        exact (congrArg _ value).trans (low_word i)
    · rv_run code
      rw [ite_eq_right hit]
      rv_run code
      have cond : (r 2 + 18446744073709551232#64 =
          r 2 + (18446744073709551200#64 + (BitVec.ofNat 64 (4 * j) + 4#64))) ↔ j = 7 := by
        rw [BitVec.add_right_inj]
        have : j < 8 := by omega
        interval_cases j <;> decide
      by_cases last : j = 7
      · rw [ite_eq_left (cond.mpr last)]
        have base : ScriptRegs r q := regs.after (by rv_keeps)
        refine .done ⟨?_, total, saved', text', check', .inl rfl⟩
        change ScriptRegs r (Btcd.RiscV.put q 21 _)
        exact base.after (by rv_keeps)
      · rw [ite_eq_right (fun h => last (cond.mp h))]
        refine ih (j + 1) (by omega) (by omega) _ heap ?_ ?_ ?_ ?_ ?_ total saved' text'
          check' fun l lt => ?_
        · have base : ScriptRegs r q := regs.after (by rv_keeps)
          exact base.after (by rv_keeps)
        · rv_fact
        · rv_fact
        · change r 2 + (18446744073709551200#64 + (BitVec.ofNat 64 (4 * j) + 4#64)) = _
          rw [show r 2 - 416#64 = r 2 + 18446744073709551200#64 by
              rw [BitVec.sub_eq_add_neg]; rfl, BitVec.add_assoc,
            show 4 * (j + 1) = 4 * j + 4 by omega, BitVec.ofNat_add]
        · rv_fact
        · rw [read_copied (changes_copy later (List.forall_mem_singleton.mpr (by region)))]
          exact rows l lt

set_option maxRecDepth 65536 in
/-- The function looks up the key of the transaction. -/
theorem leads_scriptLookup (site : ScriptSite (lib := lib) V K r flags tx utxos coins F m)
    (cover : lib.Covers (compareLibrary p))
    (cache : ScriptTable p r K.place table marks entries m) (long : key.length = 32)
    {u : Nat → Word} {mid : Memory} (regs : ScriptRegs r u) (frame : u 8 = r 2 - 608#64)
    (changes : Changes [(r 2 - 4848#64, 4848)] m mid)
    (saved : ScriptSaved p lib cell r flags mid) (text : Spells (r 2 - 608#64) key mid) :
    Leads p lib ⟨coreRV64CheckInputScriptsBase + 258#64, u, mid⟩
      (AtLookup p lib cell r flags entries key m) := by
  have stack := site.stack
  have place := site.place
  have code := saved.code .checkInputScripts
  have object := cache.object
  have vc : readLE mid (r 2 - 736#64) 8 = K.place := by
    rw [saved.place, place]
  have cacheVc : readLE mid (r 2 - 736#64) 8 = K.place := vc
  obtain ⟨u2, u9, u18, u19, u22, u23, kept⟩ := id regs
  rv_run code 398
  have size : readLE mid (K.place + 128#64) 4 = BitVec.ofNat 64 entries.length :=
    (read_copied (changes_copy changes (List.forall_mem_singleton.mpr (by
      have := cache.apart
      region)))).trans cache.size
  have pair (a c : Word) :
      let lo := slot (readLE mid a 4) entries.length
      let hi := slot (readLE mid c 4) entries.length
      (∃ i < entries.length, BitVec.setWidth 64 (BitVec.setWidth 32
        ((lo &&& 18446744073709551615#64 >>> 32 ||| hi <<< 32) >>> 0)) = BitVec.ofNat 64 i) ∧
      ∃ i < entries.length, BitVec.setWidth 64 (BitVec.setWidth 32
        ((lo &&& 18446744073709551615#64 >>> 32 ||| hi <<< 32) >>> 32)) = BitVec.ofNat 64 i := by
    intro lo hi
    obtain ⟨i, lt, eq, fit⟩ := picked (four_lt mid a) cache.small cache.some
    obtain ⟨j, lt', eq', fit'⟩ := picked (four_lt mid c) cache.small cache.some
    exact ⟨⟨i, lt, (low_half fit).trans eq⟩, j, lt', (high_half fit fit').trans eq'⟩
  have refl : Changes [(r 2 - 728#64, 8), (r 2 - 416#64, 32)] mid mid := fun _ _ => rfl
  refine leads_pause (known := fun next =>
    Changes [(r 2 - 728#64, 8), (r 2 - 416#64, 32)] mid next ∧
    readLE next (r 2 - 728#64) 8 = r 2 - 384#64 ∧
    ∀ l < 8, ∃ i < entries.length,
      readLE next (r 2 - 416#64 + BitVec.ofNat 64 (4 * l)) 4 = BitVec.ofNat 64 i)
    ⟨by region, by rv_fact, ?_⟩ ?_
  · intro l lt
    have first := pair (r 2 + 18446744073709551008#64) (r 2 + 18446744073709551012#64)
    have second := pair (r 2 + 18446744073709551016#64) (r 2 + 18446744073709551020#64)
    have third := pair (r 2 + 18446744073709551024#64) (r 2 + 18446744073709551028#64)
    have fourth := pair (r 2 + 18446744073709551032#64) (r 2 + 18446744073709551036#64)
    simp only [slot, ← size] at first second third fourth
    rw [size] at first second third fourth
    interval_cases l <;> rv_fact
    · exact first.1
    · exact first.2
    · exact second.1
    · exact second.2
    · exact third.1
    · exact third.2
    · exact fourth.1
    · exact fourth.2
  rintro next ⟨stores, check, rows⟩
  have total : Changes [(r 2 - 4848#64, 4848)] m next := by region
  have saved' : ScriptSaved p lib cell r flags next := by
    refine saved.copied (frozen_inside stores (by
        simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
        exact ⟨by region, by region⟩) stack.write)
      (changes_copy stores ?_) (changes_copy stores ?_) (changes_copy stores ?_)
      (changes_copy stores ?_) (changes_copy stores ?_) <;>
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] <;>
      exact ⟨by region, by region⟩
  have text' : Spells (r 2 - 608#64) key next :=
    spells_across text stores long (by region)
  have start : readLE mid (K.place + 104#64) 8 = table :=
    (read_copied (changes_copy changes (List.forall_mem_singleton.mpr (by
      have := cache.apart
      region)))).trans cache.start
  refine leads_probe site cover cache long 8 0 (by omega) (by omega) _ next ?_ ?_ ?_ ?_ ?_ total
    saved' text' check rows
  · exact regs.after (by rv_keeps)
  · rv_fact
  · change readLE mid (K.place + 104#64) 8 = table
    exact start
  · rv_fact
  · rv_fact

end BtcLean.Impl.ISA.RV64.Chain
