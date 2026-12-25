import BtcLean.Impl.ISA.RV64.KeyPathLeft

/-!
  # The Taproot data of the engine on RV64

  verifyWitnessProgram fills a new object with the data for a tapscript.

  Checked claims:
  * `opened_data`: without an annex the object has the start values of the two
    counters, and all other fields are zero.
  * `annex_data`: with an annex the object also has the slice of the annex.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessKeyPath

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Tokenizer (word)

variable {m t : Memory} {vm o x wit data len cap size : Word} {n k : Nat}

/-- The signature budget of a tapscript: the serialized size of the witness and 50. -/
def witnessBudget (m : Memory) (wit : Word) (n : Nat) : Word :=
  prefixWord (word n) + rowsWeight m wit n + 50 &&& 0xffffffff

/-- The size depends only on the rows. -/
theorem rowsWeight_kept (same : ∀ j < n, readLE t (wit + word (24 * j) + 8) 8 =
    readLE m (wit + word (24 * j) + 8) 8) : rowsWeight t wit n = rowsWeight m wit n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [rowsWeight, rowsWeight, ih fun j lt => same j (by omega), same n (Nat.lt_succ_self n)]

/-- The object at `o` in the memory `t` has the data for a tapscript. The `n` rows of the
witness are in the memory `m`, and `k` items are left without the annex. -/
structure TapData (m : Memory) (wit : Word) (n k : Nat) (size o : Word) (t : Memory) :
    Prop where
  /-- No OP_CODESEPARATOR has run. -/
  position : readLE t (o + 24) 4 = 0xffffffff
  /-- The signature budget. -/
  budget : readLE t (o + 60) 4 = size
  /-- The flag for a success without a run. -/
  flag : readLE t (o + 64) 1 = 0
  /-- The slice of the annex. -/
  annex : k = n ∧ readLE t o 8 = 0 ∨ 2 ≤ n ∧ k = n - 1 ∧ readLE m (lastRow wit n + 8) 8 ≠ 0 ∧
    readLE t o 8 = readLE m (lastRow wit n) 8 ∧
    readLE t (o + 8) 8 = readLE m (lastRow wit n + 8) 8 ∧
    readLE t (o + 16) 8 = readLE m (lastRow wit n + 16) 8

/-- Zero bytes are a zero word. -/
private theorem read_zero {a : Word} {l : Nat} (zero : ∀ i < l, m (a + word i) = 0) :
    readLE m a l = 0 := by
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [readLE, ih fun i lt => zero i (by omega), show m (a + BitVec.ofNat 64 l) = 0 from
      zero l (Nat.lt_succ_self l)]
    simp

/-- A store behind the first field. -/
private theorem behind {v : Word} {w : Nat} (off : Word)
    (far : ∀ i : Fin 8, w ≤ (0#64 + BitVec.ofNat 64 i.val - off).toNat) (h : Memory) :
    readLE (storeLE w h (o + off) v) o 8 = readLE h o 8 := by
  have := DisjointRead.read_field h o off 0#64 v w 8 far
  rwa [BitVec.add_zero] at this

/-- The object without an annex. -/
theorem opened_data (apart : DisjointRead o 72 vm 440) (zero : ∀ i < 72, m (o + word i) = 0)
    (low : x &&& 0xffffffff = size) : TapData m wit n n size o (opened m vm o x) := by
  have far (off k : Nat) (fits : off + k ≤ 72) (h : Memory) :
      readLE (storeLE 8 h (vm + 424#64) o) (o + word off) k = readLE h (o + word off) k :=
    ((apart.field 424 8 (by decide)).flip.field off k fits).read_store _ _
  have none : ∀ i < 8, m (o + word i) = 0 := fun i lt => zero i (by omega)
  refine ⟨?_, ?_, ?_, .inl ⟨rfl, ?_⟩⟩
  · refine (far 24 4 (by decide) _).trans ?_
    simp (disch := decide) only [word, DisjointRead.read_field]
    exact slot_four _ _ _
  · exact (far 60 4 (by decide) _).trans ((slot_four _ _ _).trans low)
  · refine (far 64 1 (by decide) _).trans ?_
    simp (disch := decide) only [word, DisjointRead.read_field]
    have one := zero 64 (by decide)
    simp only [word] at one
    simp only [readLE, BitVec.ofNat_eq_ofNat, BitVec.add_zero, one]
    rfl
  · have last := far 0 8 (by decide)
    rw [show o + word 0 = o from BitVec.add_zero o] at last
    refine (last _).trans
      ((behind 60#64 (by decide) _).trans ((behind 24#64 (by decide) _).trans ?_))
    exact read_zero none

/-- The object with an annex. -/
theorem annex_data (d : TapData m wit n n size o t) (many : 2 ≤ n)
    (some_ : readLE m (lastRow wit n + 8) 8 ≠ 0) :
    TapData m wit n (n - 1) size o (annexStored t o (readLE m (lastRow wit n) 8)
      (readLE m (lastRow wit n + 8) 8) (readLE m (lastRow wit n + 16) 8)) := by
  have far (off k : Nat) (fits : 8 ≤ off ∧ off + k ≤ 72) (h : Memory) (v : Word) :
      readLE (storeLE 8 h o v) (o + word off) k = readLE h (o + word off) k := by
    refine DisjointRead.read_store (fun i hi => ?_) _ _
    rw [BitVec.add_assoc, BitVec.add_comm, BitVec.add_sub_cancel]
    simp only [word, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  refine ⟨?_, ?_, ?_, .inr ⟨many, rfl, some_, Scan.read_eight _ _ _, ?_, ?_⟩⟩
  · refine (far 24 4 (by decide) _ _).trans ?_
    simp (disch := decide) only [word, DisjointRead.read_field]
    exact d.position
  · refine (far 60 4 (by decide) _ _).trans ?_
    simp (disch := decide) only [word, DisjointRead.read_field]
    exact d.budget
  · refine (far 64 1 (by decide) _ _).trans ?_
    simp (disch := decide) only [word, DisjointRead.read_field]
    exact d.flag
  · refine (far 8 8 (by decide) _ _).trans ?_
    simp (disch := decide) only [word, DisjointRead.read_field]
    exact Scan.read_eight _ _ _
  · exact (far 16 8 (by decide) _ _).trans (Scan.read_eight _ _ _)

/-- The object depends only on the last row of the witness. -/
theorem TapData.rows {h : Memory} (d : TapData m wit n k size o t)
    (same : ∀ off, off + 8 ≤ 24 → 2 ≤ n →
      readLE h (lastRow wit n + word off) 8 = readLE m (lastRow wit n + word off) 8) :
    TapData h wit n k size o t := by
  refine { d with annex := d.annex.imp_right fun ⟨two, left, some_, one, len, cap⟩ => ?_ }
  have zero : lastRow wit n + word 0 = lastRow wit n := BitVec.add_zero _
  have first := same 0 (by decide) two
  rw [zero] at first
  have mid : _ = readLE m (lastRow wit n + 8) 8 := same 8 (by decide) two
  exact ⟨two, left, fun none => some_ (mid.symm.trans none), one.trans first.symm,
    len.trans mid.symm, cap.trans (same 16 (by decide) two).symm⟩

end BtcLean.Impl.ISA.RV64.WitnessKeyPath
