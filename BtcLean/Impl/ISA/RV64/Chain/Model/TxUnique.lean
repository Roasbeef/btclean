import BtcLean.Impl.ISA.RV64.Chain.Go.TxAt
import BtcLean.Impl.ISA.Symbolic.Solve

/-!
  # A memory holds at most one transaction at an address

  The simple hash library reads a transaction from memory. This is a function
  only if the layout determines the transaction.

  Checked claims:
  * `tx_ext`: the body and the witnesses determine a transaction.
  * `tx_unique`: two transactions at the same address of one memory are equal.
-/

namespace BtcLean.Impl.ISA.RV64.Chain.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BlockRules
open Go Wide

/-- The body and the witnesses determine a transaction. -/
theorem tx_ext {tx tx' : Tx} (body : tx.body = tx'.body) (same : slots tx = slots tx') :
    tx = tx' := by
  have bare (b : TxBody) (w : SegwitInput) (mem : w ∈ b.inputs.val.map fun i =>
      (⟨i, ⟨[], by simp⟩⟩ : SegwitInput)) : ¬w.witness.NonEmpty := by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp mem
    simp [WitnessStack.NonEmpty]
  cases tx with
  | legacy b ne =>
    cases tx' with
    | legacy b' ne' => exact Tx.legacy.injEq .. ▸ body
    | empty v l => exact absurd (by simpa [Tx.body] using congrArg (·.inputs.val) body) ne
    | segwit v i o l some =>
      obtain ⟨w, mem, full⟩ := some
      exact absurd full (bare b w (by simp only [slots] at same; rwa [same]))
  | empty v l =>
    cases tx' with
    | legacy b' ne' => exact absurd (by simpa [Tx.body] using congrArg (·.inputs.val) body.symm) ne'
    | empty v' l' => simpa [Tx.body] using body
    | segwit v i o l some =>
      obtain ⟨w, mem, full⟩ := some
      simp only [slots] at same
      rw [← same] at mem
      cases mem
  | segwit v i o l some =>
    cases tx' with
    | legacy b' ne' =>
      obtain ⟨w, mem, full⟩ := some
      exact absurd full (bare b' w (by simp only [slots] at same; rwa [← same]))
    | empty v l =>
      obtain ⟨w, mem, full⟩ := some
      simp only [slots] at same
      rw [same] at mem
      cases mem
    | segwit v' i' o' l' some' =>
      simp only [Tx.body, TxBody.mk.injEq] at body
      obtain ⟨rfl, _, rfl, rfl⟩ := body
      simp only [slots] at same
      obtain rfl := Subtype.ext same
      rfl

variable {G G' : Program} {S S' : Given} {m : Memory} {a d : Word} {n n' : Nat}

/-- Two worlds with the same memory agree on what both hold fixed. -/
theorem read_both (still : Still S.I S.start m) (still' : Still S'.I S'.start m)
    {r : Word × Nat} (own : Within S.I r) (own' : Within S'.I r) (part : Part (a, n) r) :
    readLE S.start a n = readLE S'.start a n :=
  (read_still still own part).symm.trans (read_still still' own' part)

private theorem nat_unique {x y w : Nat} (eq : BitVec.ofNat 64 x = BitVec.ofNat 64 y)
    (hx : x < w) (hy : y < w) (le : w ≤ 2 ^ 64) : x = y := by
  have := congrArg BitVec.toNat eq
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)] at this

/-- Two byte strings of the same length at one address are equal. -/
theorem text_unique (still : Still S.I S.start m) (still' : Still S'.I S'.start m)
    {xs ys : List UInt8} (h : Text G S d xs) (h' : Text G' S' d ys)
    (size : xs.length = ys.length) : xs = ys :=
  List.ext_getElem size fun i lt lt' => UInt8.toBitVec_inj.mp <|
    ((h.bytes still i lt).symm.trans (h'.bytes still' i lt'))

/-- Two arrays of the same length at one address are equal. -/
theorem rows_unique {α : Type} {P P' : Word → α → Prop} {k : Nat}
    (one : ∀ a x y, Within S.I (a, k) → Within S'.I (a, k) → P a x → P' a y → x = y) :
    ∀ (xs ys : List α) (a : Word), xs.length = ys.length → Rows G S k P a xs →
      Rows G' S' k P' a ys → xs = ys
  | [], [], _, _, _, _ => rfl
  | x :: xs, y :: ys, a, size, h, h' => by
    rw [one a x y h.2.1 h'.2.1 h.2.2.1 h'.2.2.1,
      rows_unique one xs ys _ (Nat.succ.inj size) h.2.2.2 h'.2.2.2]

/-- Two arrays of pointers are equal. -/
theorem pointers_unique {α : Type} {P P' : Word → α → Prop}
    (still : Still S.I S.start m) (still' : Still S'.I S'.start m)
    (one : ∀ a x y, P a x → P' a y → x = y) {xs ys : List α} (size : xs.length = ys.length)
    (h : Pointers G S P d xs) (h' : Pointers G' S' P' d ys) : xs = ys :=
  rows_unique (fun a x y own own' p p' => one _ x y p (by
    rw [Given.data, read_both still still' own own' (by region)]; exact p')) xs ys d size h h'

/-- Two slice headers are equal. -/
theorem slice_unique (still : Still S.I S.start m) (still' : Still S'.I S'.start m)
    (own : Within S.I (a, 24)) (own' : Within S'.I (a, 24)) (h : Slice S a n)
    (h' : Slice S' a n') : S.data a = S'.data a ∧ n = n' :=
  ⟨read_both still still' own own' (by region), nat_unique (h.len.symm.trans
    ((read_both still still' own own' (by region)).trans h'.len)) h.small h'.small
      (by decide)⟩

/-- Two byte strings with a slice header are equal. -/
theorem item_unique (still : Still S.I S.start m) (still' : Still S'.I S'.start m)
    (own : Within S.I (a, 24)) (own' : Within S'.I (a, 24)) {xs ys : List UInt8}
    (h : ItemAt G S a xs) (h' : ItemAt G' S' a ys) : xs = ys := by
  obtain ⟨data, size⟩ := slice_unique still still' own own' h.1 h'.1
  exact text_unique still still' h.2 (data ▸ h'.2) size

private theorem four_unique {x y : UInt32} {o : Word} {r : Word × Nat}
    (still : Still S.I S.start m) (still' : Still S'.I S'.start m) (own : Within S.I r)
    (own' : Within S'.I r) (part : Part (o, 4) r)
    (h : readLE S.start o 4 = BitVec.ofNat 64 x.toNat)
    (h' : readLE S'.start o 4 = BitVec.ofNat 64 y.toNat) : x = y :=
  UInt32.toNat_inj.mp <| nat_unique (h.symm.trans
    ((read_both still still' own own' part).trans h')) x.toNat_lt y.toNat_lt (by decide)

/-- Two inputs are equal. -/
theorem input_unique (still : Still S.I S.start m) (still' : Still S'.I S'.start m)
    {i j : SegwitInput} (h : InputAt G S a i) (h' : InputAt G' S' a j) : i = j := by
  have own := h.own
  have own' := h'.own
  have hash := text_unique still still' h.hash h'.hash
    (i.input.prevout.txid.2.trans j.input.prevout.txid.2.symm)
  have index := four_unique still still' own own' (by region) h.index h'.index
  have script := item_unique still still' (own.part (by region))
    (own'.part (by region)) h.script h'.script
  have seq := four_unique still still' own own' (by region) h.sequence h'.sequence
  obtain ⟨data, size⟩ := slice_unique still still' (own.part (by region))
    (own'.part (by region)) h.witness h'.witness
  have items := rows_unique (fun a x y own own' p p' =>
    Subtype.ext (item_unique still still' own own' p p')) _ _ _ size h.items (data ▸ h'.items)
  obtain ⟨⟨⟨_, _⟩, ⟨_⟩, _⟩, _⟩ := i
  obtain ⟨⟨⟨_, _⟩, ⟨_⟩, _⟩, _⟩ := j
  simp only at hash index script seq items
  simp only [Subtype.ext hash, index, Subtype.ext script, seq, Subtype.ext items]

/-- Two outputs are equal. -/
theorem output_unique (still : Still S.I S.start m) (still' : Still S'.I S'.start m)
    {i j : TxOut} (h : OutputAt G S a i) (h' : OutputAt G' S' a j) : i = j := by
  have script := item_unique still still' (h.own.part (by region))
    (h'.own.part (by region)) h.script h'.script
  have value := UInt64.toNat_inj.mp <| nat_unique (h.value.symm.trans
    ((read_both still still' h.own h'.own (by region)).trans h'.value))
      i.value.toNat_lt j.value.toNat_lt (by decide)
  obtain ⟨_, ⟨_⟩⟩ := i
  obtain ⟨_, ⟨_⟩⟩ := j
  simp only at script value
  simp only [value, Subtype.ext script]

/-- Two transactions at the same address of one memory are equal. -/
theorem tx_unique (still : Still S.I S.start m) (still' : Still S'.I S'.start m)
    {tx tx' : Tx} (h : TxAt G S a tx) (h' : TxAt G' S' a tx') : tx = tx' := by
  have own := h.own
  have own' := h'.own
  obtain ⟨data, size⟩ := slice_unique still still' (own.part (by region))
    (own'.part (by region)) h.ins h'.ins
  have ins := pointers_unique (P := InputAt G S) (P' := InputAt G' S') still still'
    (fun _ _ _ => input_unique still still') size h.inputs (data ▸ h'.inputs)
  obtain ⟨data, size⟩ := slice_unique still still' (own.part (by region))
    (own'.part (by region)) h.outs h'.outs
  have outs := pointers_unique (P := OutputAt G S) (P' := OutputAt G' S') still still'
    (fun _ _ _ => output_unique still still') size h.outputs (data ▸ h'.outputs)
  refine tx_ext (TxBody.equivProd.injective
    (Prod.ext ?_ (Prod.ext (Subtype.ext ?_) (Prod.ext (Subtype.ext outs) ?_)))) ins
  · exact four_unique still still' own own' (by region) h.version h'.version
  · exact (slots_inputs tx).symm.trans ((congrArg _ ins).trans (slots_inputs tx'))
  · exact four_unique still still' own own' (by region) h.lockTime h'.lockTime

end BtcLean.Impl.ISA.RV64.Chain.Model
