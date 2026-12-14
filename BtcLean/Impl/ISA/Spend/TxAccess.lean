import BtcLean.Impl.ISA.Spend.TxGaps

/-!
  # Restoring the stripped transaction from the two memory sources

  The linked constructor fixture supplies the selected input header,
  selected pointer and original script. Other transaction data comes
  from the supplied storage in the gaps. The caller only has to retain
  bytes in the three regions containing the transaction.

  Checked claims:
  * All installed transaction bytes outside the selected words survive.
  * Above the input table the remaining arrays and scripts are intact.
-/

namespace BtcLean.Impl.ISA.Spend.TxFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- A transaction byte lies in the low fields, selected script, or nested storage. -/
def Region (a : Nat) : Prop :=
  (0x2000 ≤ a ∧ a < 0x4060) ∨ (0xc000 ≤ a ∧ a < 0xf000) ∨
    (0x1000000 ≤ a ∧ a < 0x4000000)

/-- The observed memory retains the transaction portions of the initial fixture. -/
def Kept (initial m : Memory) : Prop :=
  ∀ x, Region x.toNat → m x = initial x

/-- The initial memory itself retains all transaction bytes. -/
theorem Kept.refl (m : Memory) : Kept m m := fun _ _ => rfl

/-- The addresses covered by the supplied fields admit a whole-word read. -/
theorem Kept.read {initial m : Memory} {a : Word} {n : Nat}
    (same : Kept initial m) (fits : ∀ j, j < n → Region (a.toNat + j)) :
    readLE m a n = readLE initial a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have scope := fits n (Nat.lt_succ_self n)
    have width : a.toNat + n < 2 ^ 64 := by unfold Region at scope; omega
    have addr : (a + word n).toNat = a.toNat + n := by
      rw [word, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64),
        Nat.mod_eq_of_lt width]
    rw [readLE, readLE, ih (fun j hj => fits j (by omega)), same _ (addr ▸ scope)]

/-- The combined layout preserves the original selected caller over the supplied body. -/
def memory (body : TxBody) (i : Nat) (input : TxIn) (sig pk : List UInt8)
    (tail : List Segment) : Memory :=
  Segment.loadWith (fallback body i input)
    (SplitFixture.parts i body.inputs.val.length sig pk tail)

/-- The source layout and retained regions needed to read the stripped transaction. -/
structure Loader (m : Memory) (body : TxBody) (i : Nat) (input : TxIn)
    (sig pk : List UInt8) (tail : List Segment) : Prop where
  /-- All transaction fields fit in their assigned regions. -/
  bounds : TxLimits body
  /-- The index and the input correspond. -/
  selected : body.inputs.val[i]? = some input
  /-- The selected script is the one passed to the constructor. -/
  script : input.scriptSig.code.val = sig
  /-- The unlocking script fits below the linked code. -/
  sigSmall : sig.length ≤ 10000
  /-- The locking script fits below the unlocking script. -/
  pkSmall : pk.length ≤ 10000
  /-- Code and other pinned data fit before the input pointer table. -/
  images : Segment.ordered 0xf000 (tail ++ [.field 0x1000000 0x4000]) = true
  /-- The three required regions survive until the observation. -/
  kept : Kept (memory body i input sig pk tail) m

namespace Loader

variable {m : Memory} {body : TxBody} {i : Nat} {input : TxIn}
  {sig pk : List UInt8} {tail : List Segment}
  (l : Loader m body i input sig pk tail)

include l

/-- The selected slot is in range. -/
theorem valid : i < body.inputs.val.length :=
  (List.getElem?_eq_some_iff.mp l.selected).choose

/-- The constructor fixture is ordered and leaves the gaps intact. -/
theorem front : Segment.ordered 0
    (SplitFixture.parts i body.inputs.val.length sig pk tail) = true :=
  SplitFixture.ordered l.valid (l.bounds.inputs.trans (by decide)) l.sigSmall l.pkSmall l.images

/-- Every retained gap byte recovers its value from its own storage segment. -/
theorem stored {seg : Segment} (mem : seg ∈ parts body i input)
    (j : Nat) (hj : j < seg.size) (area : Region (seg.start.toNat + j))
    (hole : Gap i (seg.start.toNat + j)) : m (seg.start + word j) = seg.byte j := by
  have order := before (ordered l.bounds i input)
  have endOk : seg.start.toNat + seg.size ≤ 0x4000000 := (order.2.2 seg mem).2
  have pos : (seg.start + word j).toNat = seg.start.toNat + j := by
    rw [word, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega)]
  rw [l.kept _ (pos ▸ area), memory, gap l.valid (l.bounds.inputs.trans (by decide))
    l.sigSmall l.pkSmall l.images (pos ▸ hole)]
  exact Segment.installed order.1 mem j hj

/-- All bytes past the input table retain their installed values. -/
theorem later {seg : Segment} (mem : seg ∈ parts body i input)
    (lo : 0x2000000 ≤ seg.start.toNat) (j : Nat) (hj : j < seg.size) :
    m (seg.start + word j) = seg.byte j := by
  have endOk : seg.start.toNat + seg.size ≤ 0x4000000 :=
    ((before (ordered l.bounds i input)).2.2 seg mem).2
  have small := l.valid.trans_le l.bounds.inputs
  exact l.stored mem j hj (.inr (.inr ⟨by omega, by omega⟩))
    (.inr (.inr (.inr ⟨by omega, .inr (by omega)⟩)))

end Loader

end BtcLean.Impl.ISA.Spend.TxFixture
