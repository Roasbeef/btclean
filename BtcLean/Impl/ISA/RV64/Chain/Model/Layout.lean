import BtcLean.Impl.ISA.RV64.Chain.Go.BlockAt
import BtcLean.Impl.ISA.RV64.Chain.Model.Arena
import BtcLean.Impl.ISA.Symbolic.Number

/-!
  # Any block in the memory of the simple program

  The theorems about blocks assume that a block lies in memory as btcd stores
  it. This module writes down the bytes for each block, so the assumption can
  hold. A structure comes first and the data that it points to follows.

  Checked claims:
  * `Holds.input`, `Holds.output`, `Holds.tx` and `Holds.block`: these bytes
    satisfy `InputAt`, `OutputAt`, `TxAt` and `BlockAt`.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BlockRules
open Go Wide BtcLean.Serialize

/-- A number of `n` bytes, least significant first. -/
def le (n v : Nat) : List (BitVec 8) := (List.range n).map fun i => BitVec.ofNat 8 (v >>> (8 * i))

/-- Bytes that end at a multiple of eight. -/
def padded (bytes : List UInt8) : List (BitVec 8) :=
  bytes.map UInt8.toBitVec ++ List.replicate ((8 - bytes.length % 8) % 8) 0

/-- A slice header. -/
def sliceBytes (at_ n : Nat) : List (BitVec 8) := le 8 at_ ++ (le 8 n ++ le 8 n)

/-- The elements of an array whose data starts at `c`. -/
def heads {α : Type} (head : Nat → α → List (BitVec 8)) (body : Nat → α → List (BitVec 8)) :
    Nat → List α → List (BitVec 8)
  | _, [] => []
  | c, x :: xs => head c x ++ heads head body (c + (body c x).length) xs

/-- The data that the elements point to. -/
def bodies {α : Type} (body : Nat → α → List (BitVec 8)) : Nat → List α → List (BitVec 8)
  | _, [] => []
  | c, x :: xs => body c x ++ bodies body (c + (body c x).length) xs

/-- An array of byte strings at `a`. -/
def items (a : Nat) (xs : List (CountedList UInt8)) : List (BitVec 8) :=
  heads (fun c x => sliceBytes c x.val.length) (fun _ x => padded x.val) (a + 24 * xs.length) xs ++
    bodies (fun _ x => padded x.val) (a + 24 * xs.length) xs

/-- An array of pointers at `a`. -/
def pointers {α : Type} (body : Nat → α → List (BitVec 8)) (a : Nat) (xs : List α) :
    List (BitVec 8) :=
  heads (fun c _ => le 8 c) body (a + 8 * xs.length) xs ++ bodies body (a + 8 * xs.length) xs

/-- An input at `a`. -/
def inputBytes (a : Nat) (i : SegwitInput) : List (BitVec 8) :=
  let script := padded i.input.scriptSig.code.val
  i.input.prevout.txid.bytes.map UInt8.toBitVec ++ (le 4 i.input.prevout.vout.toNat ++ (le 4 0 ++
    (sliceBytes (a + 96) i.input.scriptSig.code.val.length ++
      (sliceBytes (a + (96 + script.length)) i.witness.val.length ++
        (le 4 i.input.sequence.toNat ++ (le 4 0 ++
          (script ++ items (a + (96 + script.length)) i.witness.val)))))))

/-- An output at `a`. -/
def outputBytes (a : Nat) (o : TxOut) : List (BitVec 8) :=
  le 8 o.value.toNat ++ (sliceBytes (a + 32) o.scriptPubKey.code.val.length ++
    padded o.scriptPubKey.code.val)

/-- A transaction at `a`. -/
def txBytes (a : Nat) (tx : Tx) : List (BitVec 8) :=
  let ins := pointers inputBytes (a + 64) (slots tx)
  le 4 tx.body.version.toNat ++ (le 4 0 ++ (sliceBytes (a + 64) (slots tx).length ++
    (sliceBytes (a + (64 + ins.length)) tx.body.outputs.val.length ++
      (le 4 tx.body.lockTime.toNat ++ (le 4 0 ++
        (ins ++ pointers outputBytes (a + (64 + ins.length)) tx.body.outputs.val))))))

/-- A block at `a`. -/
def blockBytes (a : Nat) (b : BtcLean.Block) : List (BitVec 8) :=
  le 4 b.header.version.toNat ++ (b.header.prevBlockHash.bytes.map UInt8.toBitVec ++
    (b.header.merkleRoot.bytes.map UInt8.toBitVec ++ (le 4 0 ++ (le 8 0 ++
      (le 8 (b.header.time.toNat + epoch) ++ (le 8 0 ++ (le 4 b.header.bits.toNat ++
        (le 4 b.header.nonce.toNat ++ (sliceBytes (a + 128) b.txs.val.length ++
          pointers txBytes (a + 128) b.txs.val)))))))))

/-- No function changes these bytes at `a`. -/
def Holds (S : Given) (a : Nat) (bytes : List (BitVec 8)) : Prop :=
  a + bytes.length < 2 ^ 63 ∧ ∀ j (h : j < bytes.length),
    S.I (BitVec.ofNat 64 (a + j)) ∧ S.start (BitVec.ofNat 64 (a + j)) = bytes[j]

variable {S : Given} {a c n v : Nat} {l l' : List (BitVec 8)} {serve : Word → Btcd.RiscV.State →
  Btcd.RiscV.State}

/-- The first part of the bytes. -/
theorem Holds.left (h : Holds S a (l ++ l')) : Holds S a l := by
  refine ⟨by have := h.1; rw [List.length_append] at this; omega, fun j lt => ?_⟩
  have := h.2 j (by rw [List.length_append]; omega)
  rwa [List.getElem_append_left lt] at this

/-- The rest of the bytes. -/
theorem Holds.right (h : Holds S a (l ++ l')) : Holds S (a + l.length) l' := by
  refine ⟨by have := h.1; rw [List.length_append] at this; omega, fun j lt => ?_⟩
  have := h.2 (l.length + j) (by rw [List.length_append]; omega)
  rwa [List.getElem_append_right (by omega), ← Nat.add_assoc,
    getElem_congr_idx (Nat.add_sub_cancel_left ..)] at this

/-- They are inputs. -/
theorem Holds.within (h : Holds S a l) (le_ : n ≤ l.length) :
    Within S.I (BitVec.ofNat 64 a, n) := fun x hit => by
  have hit : (x - BitVec.ofNat 64 a).toNat < n := hit
  have at_ : x = BitVec.ofNat 64 (a + (x - BitVec.ofNat 64 a).toNat) := by
    rw [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm,
      BitVec.sub_add_cancel]
  rw [at_]
  exact (h.2 _ (by omega)).1

/-- They can be read. -/
theorem Holds.shown {al : Nat} (h : Holds S a l) (even : a % al = 0) (le_ : n ≤ l.length) :
    Shown (program serve).p.readable al (BitVec.ofNat 64 a, n) := by
  have := h.1
  have eq : (BitVec.ofNat 64 a).toNat = a := by rw [BitVec.toNat_ofNat]; omega
  exact ⟨by dsimp only; rwa [eq], by dsimp only; omega, fun _ _ => trivial⟩

/-- A number has the stated length. -/
@[simp] theorem le_length : (le n v).length = n := by simp [le]

/-- They have the value of the number. -/
theorem Holds.number (h : Holds S a (le n v)) (small : n ≤ 8) (lt : v < 2 ^ (8 * n)) :
    readLE S.start (BitVec.ofNat 64 a) n = BitVec.ofNat 64 v := by
  refine BitVec.eq_of_getLsbD_eq fun i hi => ?_
  rw [readLE_bit _ _ small, BitVec.getLsbD_ofNat, decide_eq_true hi, Bool.true_and]
  by_cases inner : i < 8 * n
  · have := (h.2 (i / 8) (by rw [le_length]; omega)).2
    rw [decide_eq_true inner, Bool.true_and, Tokenizer.word, ← BitVec.ofNat_add, this]
    simp only [le, List.getElem_map, List.getElem_range, BitVec.getLsbD_ofNat,
      Nat.testBit_shiftRight, Nat.div_add_mod, decide_eq_true (show i % 8 < 8 by omega),
      Bool.true_and]
  · rw [decide_eq_false inner, Bool.false_and]
    exact (Nat.testBit_lt_two_pow (lt.trans_le (Nat.pow_le_pow_right (by decide)
      (by omega)))).symm

/-- A slice header. -/
theorem Holds.slice (h : Holds S a (sliceBytes c n)) (hc : c < 2 ^ 63) (hn : n < 2 ^ 63) :
    S.data (BitVec.ofNat 64 a) = BitVec.ofNat 64 c ∧ Slice S (BitVec.ofNat 64 a) n := by
  refine ⟨h.left.number (by decide) (by omega), ?_, hn, n, ?_, le_rfl, hn⟩
  · have := h.right.left.number (by decide) (by omega)
    rwa [le_length, BitVec.ofNat_add] at this
  · have := h.right.right.number (by decide) (by omega)
    rwa [le_length, le_length, Nat.add_assoc, BitVec.ofNat_add] at this

/-- Padded bytes end at a multiple of eight. -/
theorem padded_even (bytes : List UInt8) : (padded bytes).length % 8 = 0 := by
  simp only [padded, List.length_append, List.length_map, List.length_replicate]
  omega

/-- A byte string. -/
theorem Holds.map {bytes : List UInt8} (h : Holds S a (bytes.map UInt8.toBitVec)) :
    Text (program serve) S (BitVec.ofNat 64 a) bytes := by
  refine ⟨h.shown (Nat.mod_one _) (by simp), h.within (by simp), fun j lt => ?_⟩
  have := (h.2 j (by simpa using lt)).2
  rwa [List.getElem_map, BitVec.ofNat_add] at this

/-- A slice header has 24 bytes. -/
theorem sliceBytes_length (c n : Nat) : (sliceBytes c n).length = 24 := by simp [sliceBytes]

/-- The size of the elements. -/
theorem heads_length {α : Type} {head body : Nat → α → List (BitVec 8)} {k : Nat}
    (size : ∀ c x, (head c x).length = k) (xs : List α) (c : Nat) :
    (heads head body c xs).length = k * xs.length := by
  induction xs generalizing c with
  | nil => rfl
  | cons x xs ih => rw [heads, List.length_append, size, ih, List.length_cons]; ring

/-- The data ends at a multiple of eight. -/
theorem bodies_even {α : Type} {body : Nat → α → List (BitVec 8)}
    (even : ∀ c x, (body c x).length % 8 = 0) (xs : List α) (c : Nat) :
    (bodies body c xs).length % 8 = 0 := by
  induction xs generalizing c with
  | nil => rfl
  | cons x xs ih =>
    have := ih (c + (body c x).length)
    have := even c x
    rw [bodies, List.length_append]
    omega

/-- An array. -/
theorem Holds.rows {α : Type} {head body : Nat → α → List (BitVec 8)} {k : Nat}
    {P : Word → α → Prop} (size : ∀ c x, (head c x).length = k) (step : k % 8 = 0)
    (even : ∀ c x, (body c x).length % 8 = 0)
    (one : ∀ a c x, a % 8 = 0 → c % 8 = 0 → Holds S a (head c x) → Holds S c (body c x) →
      P (BitVec.ofNat 64 a) x) (xs : List α) (ha : a % 8 = 0) (hc : c % 8 = 0)
    (first : Holds S a (heads head body c xs)) (second : Holds S c (bodies body c xs)) :
    Rows (program serve) S k P (BitVec.ofNat 64 a) xs := by
  induction xs generalizing a c with
  | nil => trivial
  | cons x xs ih =>
    have next := first.right
    rw [size] at next
    refine ⟨first.left.shown ha (size c x).ge, first.left.within (size c x).ge,
      one a c x ha hc first.left second.left, ?_⟩
    rw [← BitVec.ofNat_add]
    have := even c x
    exact ih (by omega) (by omega) next second.right

/-- An array of pointers and its data end at a multiple of eight. -/
theorem pointers_even {α : Type} {body : Nat → α → List (BitVec 8)}
    (even : ∀ c x, (body c x).length % 8 = 0) (xs : List α) (a : Nat) :
    (pointers body a xs).length % 8 = 0 := by
  have := bodies_even even xs (a + 8 * xs.length)
  rw [pointers, List.length_append, heads_length (k := 8) fun _ _ => le_length]
  omega

/-- So does an array of byte strings. -/
theorem items_even (xs : List (CountedList UInt8)) (a : Nat) : (items a xs).length % 8 = 0 := by
  have := bodies_even (body := fun _ (x : CountedList UInt8) => padded x.val)
    (fun _ x => padded_even x.val) xs (a + 24 * xs.length)
  rw [items, List.length_append, heads_length (k := 24) fun _ _ => sliceBytes_length ..]
  omega

/-- The bound of an array. -/
theorem Holds.few {α : Type} {body : Nat → α → List (BitVec 8)} {xs : List α}
    (h : Holds S a (pointers body a xs)) : xs.length < 2 ^ 63 := by
  have := h.1
  rw [pointers, List.length_append, heads_length (k := 8) fun _ _ => le_length] at this
  omega

/-- An array of pointers. -/
theorem Holds.pointers {α : Type} {body : Nat → α → List (BitVec 8)} {P : Word → α → Prop}
    (even : ∀ c x, (body c x).length % 8 = 0)
    (one : ∀ c x, c % 8 = 0 → Holds S c (body c x) → P (BitVec.ofNat 64 c) x)
    (xs : List α) (ha : a % 8 = 0) (h : Holds S a (pointers body a xs)) :
    Pointers (program serve) S P (BitVec.ofNat 64 a) xs := by
  have data := h.right
  rw [heads_length (k := 8) fun _ _ => le_length] at data
  refine Holds.rows (fun _ _ => le_length) rfl even (fun a c x _ hc first second => ?_) xs ha
    (by omega) h.left data
  have := first.number (by decide) (by have := second.1; omega)
  rw [Given.data, this]
  exact one c x hc second

/-- A byte string with its slice header. -/
theorem Holds.item {bytes : List UInt8} (first : Holds S a (sliceBytes c bytes.length))
    (second : Holds S c (padded bytes)) :
    ItemAt (program serve) S (BitVec.ofNat 64 a) bytes := by
  have big := second.left.1
  rw [List.length_map] at big
  obtain ⟨data, slice⟩ := first.slice (by omega) (by omega)
  exact ⟨slice, by rw [data]; exact second.left.map⟩

/-- An array of byte strings. -/
theorem Holds.items (xs : List (CountedList UInt8)) (ha : a % 8 = 0) (h : Holds S a (items a xs)) :
    xs.length < 2 ^ 63 ∧ Rows (program serve) S 24
      (fun a item => ItemAt (program serve) S a item.val) (BitVec.ofNat 64 a) xs := by
  have size := heads_length (k := 24) (head := fun c (x : CountedList UInt8) =>
    sliceBytes c x.val.length) (body := fun _ (x : CountedList UInt8) => padded x.val)
    (fun _ _ => sliceBytes_length ..) xs (a + 24 * xs.length)
  have data := h.right
  rw [size] at data
  refine ⟨by have := h.left.1; omega, Holds.rows (fun _ _ => sliceBytes_length ..) rfl
    (fun _ (x : CountedList UInt8) => padded_even x.val)
    (fun a c x _ _ first second => first.item second) xs ha
    (by omega) h.left data⟩

/-- An input ends at a multiple of eight. -/
theorem inputBytes_even (a : Nat) (i : SegwitInput) : (inputBytes a i).length % 8 = 0 := by
  have := padded_even i.input.scriptSig.code.val
  have := items_even i.witness.val
    (a + (96 + (padded i.input.scriptSig.code.val).length))
  have : i.input.prevout.txid.bytes.length = 32 := i.input.prevout.txid.2
  simp only [inputBytes, List.length_append, List.length_map, le_length, sliceBytes_length]
  omega

/-- An input. -/
theorem Holds.input (i : SegwitInput) (ha : a % 8 = 0) (h : Holds S a (inputBytes a i)) :
    InputAt (program serve) S (BitVec.ofNat 64 a) i := by
  have even := padded_even i.input.scriptSig.code.val
  have hash : (i.input.prevout.txid.bytes.map UInt8.toBitVec).length = 32 := by
    rw [List.length_map]; exact i.input.prevout.txid.2
  have shown := h.shown (serve := serve) (n := 96) ha (by
    simp only [inputBytes, List.length_append, hash, le_length, sliceBytes_length]; omega)
  have own := h.within (n := 96) (by
    simp only [inputBytes, List.length_append, hash, le_length, sliceBytes_length]; omega)
  have h1 := h.right
  have h2 := h1.right.right
  have h3 := h2.right
  have h4 := h3.right
  have zone := h4.right
  have h5 := zone.right
  have h6 := h5.right
  simp only [hash, le_length, sliceBytes_length, Nat.add_assoc, Nat.reduceAdd] at h1 h2 h3 h4 h5 h6
  obtain ⟨few, stack⟩ := Holds.items (serve := serve) i.witness.val (by omega) h6
  have big := h5.left.1
  have room := h6.1
  obtain ⟨data, slice⟩ := h3.left.slice (by omega) few
  rw [← data] at stack
  refine ⟨shown, own, h.left.map, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [← BitVec.ofNat_add]
  · exact h1.left.number (by decide) i.input.prevout.vout.toNat_lt
  · exact h2.left.item h5.left
  · exact slice
  · exact stack
  · exact h4.left.number (by decide) i.input.sequence.toNat_lt

/-- An output ends at a multiple of eight. -/
theorem outputBytes_even (a : Nat) (o : TxOut) : (outputBytes a o).length % 8 = 0 := by
  have := padded_even o.scriptPubKey.code.val
  simp only [outputBytes, List.length_append, le_length, sliceBytes_length]
  omega

/-- An output. -/
theorem Holds.output (o : TxOut) (ha : a % 8 = 0) (h : Holds S a (outputBytes a o)) :
    OutputAt (program serve) S (BitVec.ofNat 64 a) o := by
  have h1 := h.right
  have h2 := h1.right
  simp only [le_length, sliceBytes_length, Nat.add_assoc, Nat.reduceAdd] at h1 h2
  refine ⟨h.shown ha ?_, h.within ?_, h.left.number (by decide) o.value.toNat_lt, ?_⟩
  · simp only [outputBytes, List.length_append, le_length, sliceBytes_length]; omega
  · simp only [outputBytes, List.length_append, le_length, sliceBytes_length]; omega
  · rw [← BitVec.ofNat_add]
    exact h1.left.item h2

/-- A transaction ends at a multiple of eight. -/
theorem txBytes_even (a : Nat) (tx : Tx) : (txBytes a tx).length % 8 = 0 := by
  have := pointers_even inputBytes_even (slots tx) (a + 64)
  have := pointers_even outputBytes_even tx.body.outputs.val
    (a + (64 + (pointers inputBytes (a + 64) (slots tx)).length))
  simp only [txBytes, List.length_append, le_length, sliceBytes_length]
  omega

/-- A transaction. -/
theorem Holds.tx (tx : Tx) (ha : a % 8 = 0) (h : Holds S a (txBytes a tx)) :
    TxAt (program serve) S (BitVec.ofNat 64 a) tx := by
  have even := pointers_even inputBytes_even (slots tx) (a + 64)
  have h1 := h.right.right
  have h2 := h1.right
  have h3 := h2.right
  have h4 := h3.right.right
  have h5 := h4.right
  simp only [le_length, sliceBytes_length, Nat.add_assoc, Nat.reduceAdd] at h1 h2 h3 h4 h5
  have room := h4.1
  have room' := h5.1
  obtain ⟨data, slice⟩ := h1.left.slice (by omega) h4.left.few
  obtain ⟨data', slice'⟩ := h2.left.slice (by omega) h5.few
  have ins := Holds.pointers (serve := serve) (P := InputAt (program serve) S)
    inputBytes_even (fun _ i even h => h.input i even)
    (slots tx) (by omega) h4.left
  have outs := Holds.pointers (serve := serve) (P := OutputAt (program serve) S)
    outputBytes_even (fun _ o even h => h.output o even)
    tx.body.outputs.val (by omega) h5
  rw [← data] at ins
  rw [← data'] at outs
  refine ⟨h.shown ha ?_, h.within ?_, h.left.number (by decide) tx.body.version.toNat_lt,
    ?_, ?_, ?_, ?_, ?_⟩
  · simp only [txBytes, List.length_append, le_length, sliceBytes_length]; omega
  · simp only [txBytes, List.length_append, le_length, sliceBytes_length]; omega
  all_goals rw [← BitVec.ofNat_add]
  · exact slice
  · exact ins
  · exact slice'
  · exact outs
  · exact h3.left.number (by decide) tx.body.lockTime.toNat_lt

/-- A block. -/
theorem Holds.block (b : BtcLean.Block) (ha : a % 8 = 0) (h : Holds S a (blockBytes a b)) :
    BlockAt (program serve) S (BitVec.ofNat 64 a) b := by
  have one : (b.header.prevBlockHash.bytes.map UInt8.toBitVec).length = 32 := by
    rw [List.length_map]; exact b.header.prevBlockHash.2
  have two : (b.header.merkleRoot.bytes.map UInt8.toBitVec).length = 32 := by
    rw [List.length_map]; exact b.header.merkleRoot.2
  have h1 := h.right
  have h2 := h1.right
  have h3 := h2.right.right
  have h4 := h3.right
  have zone := h4.right
  have h5 := zone.right
  have h6 := h5.right
  have h7 := h6.right
  have h8 := h7.right
  simp only [one, two, le_length, sliceBytes_length, Nat.add_assoc, Nat.reduceAdd]
    at h1 h2 h3 h4 zone h5 h6 h7 h8
  have big : 128 ≤ (blockBytes a b).length := by
    simp only [blockBytes, List.length_append, one, two, le_length, sliceBytes_length]; omega
  have room := h8.1
  obtain ⟨data, slice⟩ := h7.left.slice (by omega) h8.few
  have txs := Holds.pointers (serve := serve) (P := TxAt (program serve) S)
    txBytes_even (fun _ tx even h => h.tx tx even)
    b.txs.val (by omega) h8
  rw [← data] at txs
  refine ⟨h.shown ha big, h.within big, ⟨h.shown ha (by omega), h.within (by omega),
    h.left.number (by decide) b.header.version.toNat_lt, ?_, ?_, ?_, ?_, .inl ?_, ?_, ?_⟩, ?_, ?_⟩
  all_goals rw [← BitVec.ofNat_add]
  · exact h1.left.map
  · exact h2.left.map
  · exact h3.left.number (by decide) (by decide)
  · have := b.header.time.toNat_lt
    exact h4.left.number (by decide) (by rw [epoch]; omega)
  · exact zone.left.number (by decide) (by decide)
  · exact h5.left.number (by decide) b.header.bits.toNat_lt
  · exact h6.left.number (by decide) b.header.nonce.toNat_lt
  · exact slice
  · exact txs

end BtcLean.Impl.ISA.RV64.Chain.Model
