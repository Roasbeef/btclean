import BtcLean.Impl.ISA.Spend.TxRecord

/-!
  # Transaction input and output arrays in the btcd fixture

  Each array reserves one full record per list element. The selected
  input also lives at the original constructor address, so its script
  header can use the caller's existing script bytes.

  Checked claims:
  * Every installed record recovers the fields of the corresponding
    transaction input or output, using the supplied script address.
  * The selected record at 0x4000 has the same representation.
-/

namespace BtcLean.Impl.ISA.Spend.TxRecord

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The input at the address used by the existing caller has the usual TxIn layout. -/
def selected (script : Word) (input : TxIn) : Segment :=
  inputSegment 0x4000 script input

private def records {α : Type} (base : Word) (stride : Nat) (xs : List α)
    (record : Nat → α → Segment) : Segment :=
  ⟨base, stride * xs.length, fun j =>
    if hj : j / stride < xs.length then
      (record (j / stride) xs[j / stride]).byte (j % stride)
    else 0⟩

/-- All input records fit consecutively at a stride of 96 bytes. -/
def inputs (script : Nat → Word) (xs : List TxIn) : Segment :=
  records 0x2800000 96 xs (fun i => inputSegment 0 (script i))

/-- All output records fit consecutively at a stride of 32 bytes. -/
def outputs (script : Nat → Word) (xs : List TxOut) : Segment :=
  records 0x2c00000 32 xs (fun i => outputSegment 0 (script i))

variable {m : Memory}

private theorem recordAt {α : Type} {base : Word} {stride : Nat} {xs : List α}
    {record : Nat → α → Segment}
    (installed : ∀ j, j < stride * xs.length →
      m (base + word j) = (records base stride xs record).byte j)
    (i : Nat) (hi : i < xs.length) (j : Nat) (hj : j < stride) :
    m (base + word (stride * i) + word j) = (record i xs[i]).byte j := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have h := Nat.mul_le_mul_left stride hi
  rw [Nat.mul_succ] at h
  rw [installed _ (by omega)]
  have div : (stride * i + j) / stride = i := by
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hj, Nat.zero_add]
  have rem : (stride * i + j) % stride = j := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]
  simp only [records, div, rem, dite_eq_left hi]

/-- The original selected script header suffices when only the other record bytes
come from transaction memory. -/
theorem selectedFrom {script : Word} {input : TxIn}
    (bytes : ∀ j, j < 96 → (j < 40 ∨ 64 ≤ j) →
      m (0x4000 + word j) = (selected script input).byte j)
    (header : ScriptAt m 0x4028 script input.scriptSig.code.val.length) :
    InputAt m 0x4000 script input :=
  inputFrom bytes header

/-- The installed selected record exposes the full legacy input at 0x4000. -/
theorem selectedAt {script : Word} {input : TxIn}
    (installed : ∀ j, j < (selected script input).size →
      m ((selected script input).start + word j) = (selected script input).byte j) :
    InputAt m 0x4000 script input :=
  inputAt installed

/-- At every valid input index the installed array contains the original input fields. -/
theorem inputsAt {script : Nat → Word} {xs : List TxIn}
    (installed : ∀ j, j < (inputs script xs).size →
      m ((inputs script xs).start + word j) = (inputs script xs).byte j)
    (i : Nat) (hi : i < xs.length) :
    InputAt m (0x2800000 + word (96 * i)) (script i) xs[i] :=
  inputAt (recordAt (base := 0x2800000) (stride := 96)
    (record := fun j => inputSegment 0 (script j)) installed i hi)

/-- At every valid output index the installed array contains the original output fields. -/
theorem outputsAt {script : Nat → Word} {xs : List TxOut}
    (installed : ∀ j, j < (outputs script xs).size →
      m ((outputs script xs).start + word j) = (outputs script xs).byte j)
    (i : Nat) (hi : i < xs.length) :
    OutputAt m (0x2c00000 + word (32 * i)) (script i) xs[i] :=
  outputAt (recordAt (base := 0x2c00000) (stride := 32)
    (record := fun j => outputSegment 0 (script j)) installed i hi)

end BtcLean.Impl.ISA.Spend.TxRecord
