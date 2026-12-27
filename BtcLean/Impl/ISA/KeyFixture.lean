import BtcLean.Impl.ISA.TaprootHashed
import BtcLean.Impl.ISA.TaprootSpent
import BtcLean.Impl.ISA.WitnessFixture

/-!
  # The cached hashes and the spent output of a key spend

  A concrete memory for btcd's key path of Taproot needs more than the witness.
  The five hashes of BIP341 follow the three hashes of BIP143. Behind them are
  the method table of the fetcher and the record of the output that the signed
  input spends. All segments lie between the table of the witness items and the
  items.

  Checked claims:
  - the segments do not overlap each other or the witness;
  - a memory with the segments holds the hashes, the method and the output.
-/

namespace BtcLean.Impl.ISA.KeyFixture

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment)
open BtcLean.Impl.ISA.Spend.TxFixture (slots)
open BtcLean.Impl.ISA.Taproot (Hashed SpentAt)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.WitnessFixture (Room cache store)
open BtcLean.Script.Sighash (inputCommitments)
open BtcLean.Script.Sighash.Taproot

/-- The five cached hashes of a transaction that spends `outs`. -/
def sums (body : TxBody) (outs : List TxOut) : List UInt8 :=
  shaPrevouts (inputCommitments body) ++ (shaSequences (inputCommitments body) ++
    (shaOutputs body.outputs.val ++ (shaScriptPubKeys outs ++ shaAmounts outs)))

/-- The address of the method table of the fetcher. -/
def table (base : Word) : Word := base + word 0x8001000

/-- The address of the record of the spent output. -/
def record (base : Word) : Word := base + word 0x8002000

/-- The words of the record of an output: the amount and the slice of the script. -/
def fields (amount script size : Word) (k : Nat) : Word :=
  if k = 0 then amount else if k = 1 then script else size

/-- The hashes, the method of the fetcher and the record of the spent output. -/
def parts (base : Word) (body : TxBody) (outs : List TxOut) (method amount script size : Word) :
    List Segment :=
  [.image (cache base + word 96) ((sums body outs).map UInt8.toBitVec).toArray,
    .field (table base + 24) method, slots (record base) 4 (fields amount script size)]

variable {base x method amount script size : Word} {body : TxBody} {outs : List TxOut}
  {items : List (List UInt8)} {m : Memory} {n lower : Nat} {P : Word → Prop}

/-- The five hashes together have 160 bytes. -/
theorem sums_length : (sums body outs).length = 160 := by
  simp [sums, shaPrevouts, shaSequences, shaOutputs, shaScriptPubKeys, shaAmounts,
    Sha256.sha256_length]

/-- The addresses as numbers. -/
theorem places (r : Room base items) : (cache base + word 96).toNat = base.toNat + 0x8000060 ∧
    (table base + 24).toNat = base.toNat + 0x8001018 ∧
      (record base).toNat = base.toNat + 0x8002000 := by
  have := r.2.2.2
  refine ⟨?_, ?_, ?_⟩
  · rw [cache, word, word, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat]
    omega
  · rw [table, word, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat]
    change ((_ + _) % _ + 24) % _ = _
    omega
  rw [record, word, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- The segments follow each other. -/
theorem ordered (r : Room base items) (low : lower ≤ base.toNat + 0x8000060) :
    Segment.ordered lower (parts base body outs method amount script size) = true := by
  obtain ⟨one, two, three⟩ := places r
  have := r.2.2.2
  simp only [parts, Segment.ordered, slots, Segment.image, Segment.field, List.size_toArray,
    List.length_map, sums_length, one, two, three, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨by omega, by omega, by omega, trivial⟩

/-- The segments lie in a small part of the witness area. -/
theorem outside (r : Room base items)
    (away : x.toNat < base.toNat + 0x8000060 ∨ base.toNat + 0x8010000 ≤ x.toNat) :
    ∀ part ∈ parts base body outs method amount script size,
      part.size ≤ (x - part.start).toNat := by
  intro part mem
  obtain ⟨one, two, three⟩ := places r
  have := r.2.2.2
  have := x.isLt
  simp only [parts, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · change ((sums body outs).map UInt8.toBitVec).toArray.size ≤ (x - (cache base + word 96)).toNat
    rw [List.size_toArray, List.length_map, sums_length, BitVec.toNat_sub, one]
    omega
  · change 8 ≤ (x - (table base + 24)).toNat
    rw [BitVec.toNat_sub, two]
    omega
  change 8 * 4 ≤ (x - record base).toNat
  rw [BitVec.toNat_sub, three]
  omega

/-- The bytes of the segments are in the memory. -/
def Installed (base : Word) (body : TxBody) (outs : List TxOut)
    (method amount script size : Word) (m : Memory) : Prop :=
  ∀ seg ∈ parts base body outs method amount script size, ∀ j < seg.size,
    m (seg.start + word j) = seg.byte j

/-- What holds in the area of the segments. -/
def Around (base : Word) (P : Word → Prop) : Prop :=
  ∀ x : Word, base.toNat + 0x8000060 ≤ x.toNat → x.toNat < base.toNat + 0x8010000 → P x

private theorem range (r : Room base items) (around : Around base P) {a : Word}
    (low : base.toNat + 0x8000060 ≤ a.toNat) (high : a.toNat + n ≤ base.toNat + 0x8010000) :
    Span P a n := by
  have := r.2.2.2
  refine ⟨by omega, fun i lt => around _ ?_ ?_⟩ <;>
    · rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega

private theorem sum_at (there : Installed base body outs method amount script size m) (off : Nat)
    (fits : off + 32 ≤ 160) :
    ShaReply.argument m (cache base + word 96 + word off) 32 =
      ((sums body outs).drop off).take 32 := by
  have long : (((sums body outs).drop off).take 32).length = 32 := by
    rw [List.length_take, List.length_drop, sums_length]
    omega
  refine ShaReply.reads (by rw [long]; rfl) (by omega) fun j hj => ?_
  rw [long] at hj
  rw [BitVec.add_assoc, word, word, ← BitVec.ofNat_add]
  refine (there (.image (cache base + word 96) ((sums body outs).map UInt8.toBitVec).toArray)
    (by simp [parts]) (off + j) (by
      change off + j < ((sums body outs).map UInt8.toBitVec).toArray.size
      rw [List.size_toArray, List.length_map, sums_length]
      omega)).trans ?_
  change ((sums body outs).map UInt8.toBitVec).toArray[off + j]! = _
  rw [getElem!_pos _ _ (by rw [List.size_toArray, List.length_map, sums_length]; omega)]
  simp

private theorem piece {all left mid right : List UInt8} {off : Nat}
    (split : all = left ++ (mid ++ right)) (before : left.length = off) (size : mid.length = 32) :
    (all.drop off).take 32 = mid := by
  rw [split, List.drop_left' before, List.take_left' size]

/-- The memory holds the hashes of the transaction. -/
theorem hashed (r : Room base items)
    (there : Installed base body outs method amount script size m) (around : Around base P) :
    Hashed P m (cache base) body outs := by
  have at_ := (places r).1
  have one : (shaPrevouts (inputCommitments body)).length = 32 := Sha256.sha256_length _
  have two : (shaSequences (inputCommitments body)).length = 32 := Sha256.sha256_length _
  have three : (shaOutputs body.outputs.val).length = 32 := Sha256.sha256_length _
  have four : (shaScriptPubKeys outs).length = 32 := Sha256.sha256_length _
  have five : (shaAmounts outs).length = 32 := Sha256.sha256_length _
  have part (off : Nat) (fits : off + 32 ≤ 160) (a : Word)
      (eq : a = cache base + word 96 + word off) :
      ShaReply.argument m a 32 = ((sums body outs).drop off).take 32 := eq ▸ sum_at there off fits
  have place (off : Nat) (a : Word) (eq : a = word 96 + word off) :
      cache base + a = cache base + word 96 + word off := by rw [eq, BitVec.add_assoc]
  have room : (cache base + word 96).toNat + 160 ≤ base.toNat + 0x8010000 := by omega
  refine ⟨fun zero => ?_, range r around at_.ge room, ?_, ?_, ?_, ?_, ?_⟩
  · rw [zero] at at_
    have : ((0 : Word) + word 96).toNat = 96 := by decide
    have := r.2.1
    omega
  · exact (part 0 (by decide) _ (place 0 _ (by decide))).trans (piece (left := []) rfl rfl one)
  · exact (part 32 (by decide) _ (place 32 _ (by decide))).trans (piece rfl one two)
  · exact (part 64 (by decide) _ (place 64 _ (by decide))).trans
      (piece (List.append_assoc _ _ _).symm (by simp [one, two]) three)
  · exact (part 96 (by decide) _ (place 96 _ (by decide))).trans
      (piece (left := shaPrevouts (inputCommitments body) ++
          (shaSequences (inputCommitments body) ++ shaOutputs body.outputs.val))
        (right := shaAmounts outs) (by simp [sums]) (by simp [one, two, three]) four)
  exact (part 128 (by decide) _ (place 128 _ (by decide))).trans
    (piece (left := shaPrevouts (inputCommitments body) ++ (shaSequences (inputCommitments body) ++
        (shaOutputs body.outputs.val ++ shaScriptPubKeys outs)))
      (right := []) (by simp [sums]) (by simp [one, two, three, four]) five)

/-- The memory holds the method of the fetcher. -/
theorem method_at (there : Installed base body outs method amount script size m) :
    readLE m (table base + 24) 8 = method := by
  have := Spend.TxFixture.slotAt (m := m) (base := table base + 24) (size := 1)
    (ptr := fun _ => method) 0 (by decide) fun j hj zero => by
      refine (there (.field (table base + 24) method) (by simp [parts]) j hj).trans ?_
      change (method >>> (8 * j)).truncate 8 = (method >>> (8 * (j % 8))).truncate 8
      rw [show j % 8 = j by omega]
  simpa [word] using this

/-- The words of the record. -/
theorem record_at (there : Installed base body outs method amount script size m) (k : Nat)
    (lt : k < 4) : readLE m (record base + word (8 * k)) 8 = fields amount script size k :=
  Spend.TxFixture.slotAt k lt fun j hj _ =>
    there (slots (record base) 4 (fields amount script size)) (.tail _ (.tail _ (.head _))) j hj

/-- The memory holds the spent output. -/
theorem spent_at {out : TxOut} {most : Nat} (r : Room base items)
    (there : Installed base body outs method out.value.toBitVec script
      (word out.scriptPubKey.code.val.length) m) (around : Around base P)
    (text : Span P script out.scriptPubKey.code.val.length)
    (bytes : ∀ j (h : j < out.scriptPubKey.code.val.length),
      m (script + word j) = out.scriptPubKey.code.val[j].toBitVec)
    (short : 400 + out.scriptPubKey.code.val.length ≤ most)
    (legal : most < 2 ^ 63 ∨ out.scriptPubKey.code.val.length < 2 ^ 63 := by left; decide) :
    SpentAt P m (record base) out most := by
  have at_ := (places r).2.2
  have small := out.scriptPubKey.code.property
  have amount : readLE m (record base) 8 = out.value.toBitVec := by
    simpa [word, fields] using record_at there 0 (by decide)
  have ptr : readLE m (record base + 8) 8 = script := record_at there 1 (by decide)
  have size : readLE m (record base + 8 + 8) 8 = word out.scriptPubKey.code.val.length := by
    rw [BitVec.add_assoc]
    exact record_at there 2 (by decide)
  have count : Spend.TxRead.count m (record base + 8) = out.scriptPubKey.code.val.length := by
    rw [Spend.TxRead.count, size, word, BitVec.toNat_ofNat]
    omega
  refine ⟨fun zero => ?_, ?_, range r around (by omega) (by omega), ?_, ?_, ?_, ?_⟩
  · rw [zero] at at_
    have : (0 : Word).toNat = 0 := rfl
    have := r.2.1
    omega
  · have := r.1
    omega
  · rw [ptr, count]
    exact text
  · rw [count]
    exact short
  · rw [count, show readLE m (record base + 24) 8 = word out.scriptPubKey.code.val.length from
      record_at there 3 (by decide), word, BitVec.toNat_ofNat]
    exact ⟨by omega, by omega⟩
  have read : (Spend.TxRead.script m (record base + 8)).code.val = out.scriptPubKey.code.val := by
    change ShaReply.argument m _ _ = _
    rw [ptr, size]
    exact ShaReply.reads rfl (by omega) bytes
  obtain ⟨value, ⟨⟨code, limit⟩⟩⟩ := out
  dsimp only at amount read
  unfold Spend.TxRead.output
  rw [amount]
  have same : Spend.TxRead.script m (record base + 8) = ⟨⟨code, limit⟩⟩ := by
    generalize Spend.TxRead.script m (record base + 8) = other at read
    obtain ⟨⟨text, bound⟩⟩ := other
    dsimp only at read
    subst read
    rfl
  rw [same]

end BtcLean.Impl.ISA.KeyFixture
