import BtcLean.Impl.ISA.SpentRows
import BtcLean.Impl.ISA.WitnessFixture

/-!
  # A fetcher for all spent outputs in an example memory

  A caller that passes no cached signature hashes gives NewEngine a fetcher that finds every
  spent output. In the example the state of this fetcher is a pointer to the transaction,
  followed by one record for each spent output. The method table, the state and the scripts of
  the outputs start at one address, which each architecture chooses.

  Checked claims:
  * The segments do not overlap, and they change only the area behind that address.
  * The method table names the method of the fetcher, and its state refers to the transaction.
  * The records hold the spent outputs with their scripts.
  * If no two inputs spend the same outpoint, a search for the outpoint finds the output of
    every input.
-/

namespace BtcLean.Impl.ISA.LedgerFixture

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment)
open BtcLean.Impl.ISA.SigHashes (OutputAt)
open BtcLean.Impl.ISA.Spend.TxFixture (slots pool scriptPtr)
open BtcLean.Impl.ISA.Spend.TxRead (count)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.WitnessFixture (header)

/-- The state of the fetcher. The method table starts at `base`. -/
def finder (base : Word) : Word := base + word 32

/-- The address of the scripts of the spent outputs. -/
def scripts (base : Word) : Word := base + word 0x1000000

/-- The scripts of the spent outputs. -/
def locks (outs : List TxOut) : List (List UInt8) := outs.map (·.scriptPubKey.code.val)

/-- The method table with the method in the fourth word, then the pointer to the transaction,
and then the records of the spent outputs. -/
def book (base method tx : Word) (outs : List TxOut) (k : Nat) : Word :=
  if k = 3 then method
  else if k = 4 then tx
  else if k < 5 then 0
  else
    let j := (k - 5) / 4
    let lock := (locks outs).getD j []
    if (k - 5) % 4 = 0 then ((outs[j]?.map TxOut.value).getD 0).toBitVec
    else header (scriptPtr (scripts base) (locks outs) j) lock.length ((k - 5) % 4 - 1)

/-- The method table, the state of the fetcher and the scripts. -/
def parts (base method tx : Word) (outs : List TxOut) : List Segment :=
  [slots base (5 + 4 * outs.length) (book base method tx outs), pool (scripts base) (locks outs)]

/-- The base address leaves space for the outputs. Their scripts have at most 320 MiB
together. -/
def Room (base : Word) (outs : List TxOut) : Prop :=
  base.toNat % 8 = 0 ∧ 0x1000 ≤ base.toNat ∧ outs.length ≤ 2 ^ 15 ∧
    (locks outs).flatten.length ≤ 5 * 2 ^ 26 ∧ base.toNat + 0x20000000 ≤ 2 ^ 63

instance (base : Word) (outs : List TxOut) : Decidable (Room base outs) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The bytes of the segments are in the memory. -/
def Installed (base method tx : Word) (outs : List TxOut) (m : Memory) : Prop :=
  ∀ seg ∈ parts base method tx outs, ∀ j < seg.size, m (seg.start + word j) = seg.byte j

/-- What holds in the area of the segments. -/
def Around (base : Word) (P : Word → Prop) : Prop :=
  ∀ x : Word, base.toNat ≤ x.toNat → x.toNat < base.toNat + 0x20000000 → P x

variable {base method tx x : Word} {outs : List TxOut} {m : Memory} {P : Word → Prop}
  {lower n k most : Nat}

/-- The addresses as numbers. -/
theorem places (r : Room base outs) : (finder base).toNat = base.toNat + 32 ∧
    (scripts base).toNat = base.toNat + 0x1000000 := by
  obtain ⟨-, -, -, -, high⟩ := r
  constructor
  · rw [finder, BitVec.toNat_add, word, BitVec.toNat_ofNat]
    omega
  · rw [scripts, BitVec.toNat_add, word, BitVec.toNat_ofNat]
    omega

/-- The segments follow each other. -/
theorem ordered (r : Room base outs) (low : lower ≤ base.toNat) :
    Segment.ordered lower (parts base method tx outs) = true := by
  have two := (places r).2
  obtain ⟨-, -, few, long, high⟩ := r
  simp only [parts, Segment.ordered, slots, pool, Segment.image, List.size_toArray,
    List.length_map, two, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨by omega, by omega, trivial⟩

/-- The segments lie behind the base address. -/
theorem outside (r : Room base outs)
    (away : x.toNat < base.toNat ∨ base.toNat + 0x20000000 ≤ x.toNat) :
    ∀ part ∈ parts base method tx outs, part.size ≤ (x - part.start).toNat := by
  intro part mem
  have two := (places r).2
  obtain ⟨-, -, few, long, high⟩ := r
  have := x.isLt
  simp only [parts, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · change 8 * (5 + 4 * outs.length) ≤ (x - base).toNat
    rw [BitVec.toNat_sub]
    omega
  change ((locks outs).flatten.map UInt8.toBitVec).toArray.size ≤ (x - scripts base).toNat
  rw [List.size_toArray, List.length_map, BitVec.toNat_sub, two]
  omega

private theorem range (r : Room base outs) (around : Around base P) {a : Word}
    (low : base.toNat ≤ a.toNat) (high : a.toNat + n ≤ base.toNat + 0x20000000) :
    Span P a n := by
  have := r.2.2.2.2
  refine ⟨by omega, fun i lt => around _ ?_ ?_⟩ <;>
    · rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega

/-- A word of the method table or of the state of the fetcher. -/
theorem word_at (there : Installed base method tx outs m) (few : k < 5 + 4 * outs.length) :
    readLE m (base + word (8 * k)) 8 = book base method tx outs k :=
  Spend.TxFixture.slotAt k few fun j hj _ => there _ (.head _) j hj

/-- The method table names the method. -/
theorem method_at (r : Room base outs) (there : Installed base method tx outs m)
    (around : Around base P) :
    Span P (base + 24) 8 ∧ readLE m (base + 24) 8 = method := by
  refine ⟨range r around ?_ ?_, word_at there (k := 3) (by omega)⟩ <;>
    · have := r.2.2.2.2
      rw [BitVec.toNat_add, show (24 : Word).toNat = 24 from rfl]
      omega

/-- The state of the fetcher starts with the pointer to the transaction. -/
theorem tx_at (r : Room base outs) (there : Installed base method tx outs m)
    (around : Around base P) :
    Span P (finder base) 8 ∧ readLE m (finder base) 8 = tx := by
  have := (places r).1
  exact ⟨range r around (by omega) (by omega), word_at there (k := 4) (by omega)⟩

/-- A part of the pool of scripts. -/
private theorem part_le {xs : List (List UInt8)} (lt : k < xs.length) :
    (xs.take k).flatten.length + xs[k].length ≤ xs.flatten.length := by
  conv => rhs; rw [← List.take_append_drop k xs]
  rw [List.flatten_append, List.drop_eq_getElem_cons lt, List.flatten_cons]
  simp only [List.length_append]
  omega

/-- A record holds its spent output. -/
theorem output_at (r : Room base outs) (there : Installed base method tx outs m)
    (around : Around base P) (lt : k < outs.length)
    (short : 400 + outs[k].scriptPubKey.code.val.length ≤ most) :
    OutputAt P m (finder base + 8 + word (32 * k)) outs[k] most := by
  obtain ⟨one, two⟩ := places r
  have wide := range (n := 32) (P := P) r around (a := finder base + 8 + word (32 * k))
  have far {a : Word} {n : Nat} := range (n := n) (P := P) r around (a := a)
  obtain ⟨even, low, many, long, high⟩ := r
  have here : k < (locks outs).length := by rwa [locks, List.length_map]
  have part := part_le here
  have lock : (locks outs)[k] = outs[k].scriptPubKey.code.val := by simp [locks]
  rw [lock] at part
  have cell (o : Nat) (few : o < 4) :
      readLE m (finder base + 8 + word (32 * k) + word (8 * o)) 8 =
        if o = 0 then outs[k].value.toBitVec else
          header (scriptPtr (scripts base) (locks outs) k)
            outs[k].scriptPubKey.code.val.length (o - 1) := by
    have at_ : finder base + 8 + word (32 * k) + word (8 * o) =
        base + word (8 * (5 + 4 * k + o)) := by
      unfold finder
      rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc, word, word, word, word,
        ← BitVec.ofNat_add, show (8 : Word) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add,
        ← BitVec.ofNat_add]
      exact congrArg (fun n => base + BitVec.ofNat 64 n) (by omega)
    rw [at_, word_at there (by omega), book, ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega),
      show (5 + 4 * k + o - 5) / 4 = k by omega, show (5 + 4 * k + o - 5) % 4 = o by omega]
    simp only [List.getElem?_eq_getElem lt, Option.map_some, Option.getD_some,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem here, lock]
  have amount : readLE m (finder base + 8 + word (32 * k)) 8 = outs[k].value.toBitVec :=
    (congrArg (readLE m · 8) (BitVec.add_zero _).symm).trans (cell 0 (by decide))
  have ptr : readLE m (finder base + 8 + word (32 * k) + 8) 8 =
      scriptPtr (scripts base) (locks outs) k := cell 1 (by decide)
  have len : readLE m (finder base + 8 + word (32 * k) + 8 + 8) 8 =
      word outs[k].scriptPubKey.code.val.length := by
    rw [BitVec.add_assoc _ 8 8]
    exact cell 2 (by decide)
  have cap : readLE m (finder base + 8 + word (32 * k) + 24) 8 =
      word outs[k].scriptPubKey.code.val.length := cell 3 (by decide)
  have size : count m (finder base + 8 + word (32 * k) + 8) =
      outs[k].scriptPubKey.code.val.length := by
    rw [count, len, word, BitVec.toNat_ofNat]
    omega
  have place : (finder base + 8 + word (32 * k)).toNat = base.toNat + 40 + 32 * k := by
    rw [BitVec.toNat_add, BitVec.toNat_add, word, BitVec.toNat_ofNat, one,
      show (8 : Word).toNat = 8 from rfl]
    omega
  have text : (scriptPtr (scripts base) (locks outs) k).toNat =
      base.toNat + 0x1000000 + ((locks outs).take k).flatten.length := by
    rw [scriptPtr, BitVec.toNat_add, word, BitVec.toNat_ofNat, two]
    omega
  have room : count m (finder base + 8 + word (32 * k) + 8) ≤
      (readLE m (finder base + 8 + word (32 * k) + 24) 8).toNat ∧
      (readLE m (finder base + 8 + word (32 * k) + 24) 8).toNat < 2 ^ 63 := by
    rw [size, cap, word, BitVec.toNat_ofNat]
    omega
  refine ⟨⟨fun zero => ?_, by omega, wide (by omega) (by omega), ?_, by omega, room, ?_⟩, room⟩
  · rw [zero] at place
    exact absurd place (by rw [show (0 : Word).toNat = 0 from rfl]; omega)
  · rw [ptr, size]
    exact far (by omega) (by omega)
  · have script : Spend.TxRead.slice m (finder base + 8 + word (32 * k) + 8) =
        outs[k].scriptPubKey.code.val :=
      Spend.TxRead.readSlice ptr len (by omega) fun j hj => by
        have one := Spend.TxFixture.poolAt (there _ (.tail _ (.head _))) k here j (by rwa [lock])
        rw [one]
        simp only [lock]
    generalize outs[k] = out at amount script
    obtain ⟨value, ⟨⟨code, fits⟩⟩⟩ := out
    unfold Spend.TxRead.output Spend.TxRead.script
    simp only [script, amount]

/-- The output that the fetcher finds for an outpoint. -/
def lookup (body : TxBody) (outs : List TxOut) (point : OutPoint) : Option TxOut :=
  outs[(body.inputs.val.map TxIn.prevout).idxOf point]?

/-- If no two inputs spend the same outpoint, then the fetcher finds the output of every input. -/
theorem found {body : TxBody} (apart : (body.inputs.val.map TxIn.prevout).Nodup)
    (every : outs.length = body.inputs.val.length) :
    outs.map Option.some = body.inputs.val.map (lookup body outs ·.prevout) := by
  refine List.ext_getElem (by rw [List.length_map, List.length_map, every]) fun k one two => ?_
  rw [List.length_map] at one two
  rw [List.getElem_map, List.getElem_map, lookup]
  have here : k < (body.inputs.val.map TxIn.prevout).length := by rwa [List.length_map]
  have point : body.inputs.val[k].prevout = (body.inputs.val.map TxIn.prevout)[k] := by
    rw [List.getElem_map]
  rw [point, apart.idxOf_getElem k here, List.getElem?_eq_getElem one]

end BtcLean.Impl.ISA.LedgerFixture
