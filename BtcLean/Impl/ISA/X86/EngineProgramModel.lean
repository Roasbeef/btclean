import BtcLean.Impl.ISA.RV64.EngineProgramStored
import BtcLean.Impl.ISA.X86.EnginePushModel

/-!
  # The model of an x86-64 engine with a witness program

  The witness helper stores the program before the tokenizer is set up. The
  lookup of the spent output stores three zero words at the end. All these words
  are apart from the other fields.

  Checked claims:
  * The order of the stores does not matter, with and without the P2SH mark.
  * The program does not change another field, and the engine holds its words.
-/

namespace BtcLean.Impl.ISA.X86.NewEngine

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.RV64.BuildWitness (stored)
open BtcLean.Impl.ISA.RV64.NewEngine (txCopy tokenFields tokenizer withOutputs)

set_option maxRecDepth 32768

/-- The words of a witness program in the engine. -/
structure ProgramWords where
  /-- The version. -/
  ver : Word
  /-- The address of the program. It is a part of a script. -/
  ptr : Word
  /-- The length of the program. -/
  len : Word
  /-- The capacity of the slice. -/
  cap : Word

/-- The stores of the witness helper, if there is a program. -/
def helped (g : Option ProgramWords) (m : Memory) (vm : Word) : Memory :=
  g.elim m fun g => stored m vm g.ver g.ptr g.len g.cap

/-- All stores for a witness program, if there is one. The table of the spent
outputs is at `o.1`, and it has `o.2` entries. Without a fetcher both are zero. -/
def holding (g : Option ProgramWords) (m : Memory) (vm : Word) (o : Word × Word := (0, 0)) :
    Memory :=
  g.elim m fun g => withOutputs (stored m vm g.ver g.ptr g.len g.cap) vm o.1 o.2 o.2

variable {m : Memory} {vm off v : Word} {n : Nat} {g : Option ProgramWords} {o : Word × Word}

/-- Stores to two fields commute. -/
theorem store_swap {o w : Word} {k : Nat}
    (apart : off.toNat + n ≤ o.toNat ∨ o.toNat + k ≤ off.toNat)
    (fits : off.toNat + n ≤ 440 ∧ o.toNat + k ≤ 440) :
    storeLE n (storeLE k m (vm + o) w) (vm + off) v =
      storeLE k (storeLE n m (vm + off) v) (vm + o) w := by
  have hit (x o : Word) (n : Nat) (fits : o.toNat + n ≤ 440) (lt : (x - (vm + o)).toNat < n) :
      o.toNat ≤ (x - vm).toNat ∧ (x - vm).toNat < o.toNat + n := by
    rw [← BitVec.sub_sub, BitVec.toNat_sub] at lt
    have := (x - vm).isLt
    omega
  funext x
  simp only [storeLE]
  split <;> split <;> try rfl
  rename_i one two
  have := hit x off n fits.1 one
  have := hit x o k fits.2 two
  omega

/-- A store to another field and the stores of the witness helper commute. -/
theorem store_helped (apart : off.toNat + n ≤ 384 ∨ 416 ≤ off.toNat) (fits : off.toNat + n ≤ 440) :
    storeLE n (helped g m vm) (vm + off) v = helped g (storeLE n m (vm + off) v) vm := by
  cases g with
  | none => rfl
  | some g =>
    have move (o w : Word) (m : Memory) (at_ : 384 ≤ o.toNat ∧ o.toNat + 8 ≤ 416) :
        storeLE n (storeLE 8 m (vm + o) w) (vm + off) v =
          storeLE 8 (storeLE n m (vm + off) v) (vm + o) w :=
          store_swap (by omega) (by omega)
    simp only [helped, Option.elim_some, stored]
    iterate 4 rw [move _ _ _ (by decide)]

/-- The stores for the tokenizer, the transaction and the input index commute
with the stores of the witness helper. -/
theorem finished_helped (m b : Memory) (vm text len cap tx index : Word) :
    storeLE 8 (txCopy m (tokenizer (helped g b vm) vm text len cap) vm tx) (vm + 72) index =
      helped g (storeLE 8 (txCopy m (tokenizer b vm text len cap) vm tx) (vm + 72) index) vm := by
  simp (disch := decide) only [tokenizer, tokenFields, txCopy, List.foldl_cons, List.foldl_nil,
    store_helped]

private theorem keep {o w : Word} (out : off.toNat + n ≤ o.toNat ∨ o.toNat + 8 ≤ off.toNat)
    (small : o.toNat + 8 ≤ 440 ∧ off.toNat + n ≤ 440) :
    readLE (storeLE 8 m (vm + o) w) (vm + off) n = readLE m (vm + off) n := by
  apply DisjointRead.read_store
  intro i lt
  rw [BitVec.add_assoc, ← BitVec.sub_sub, BitVec.add_comm vm, BitVec.add_sub_cancel,
    BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- The stores of the witness helper do not change another field. -/
theorem read_helped (apart : off.toNat + n ≤ 384 ∨ 416 ≤ off.toNat) (fits : off.toNat + n ≤ 440) :
    readLE (helped g m vm) (vm + off) n = readLE m (vm + off) n := by
  cases g with
  | none => rfl
  | some g =>
    simp only [helped, Option.elim_some, stored]
    iterate 4 rw [keep (by simp only [BitVec.reduceToNat]; omega) ⟨by decide, fits⟩]

/-- The other fields do not depend on the program. The words from 104 to 127 are
the answer of the output lookup. -/
theorem read_holding (apart : off.toNat + n ≤ 384 ∨ 416 ≤ off.toNat)
    (outputs : off.toNat + n ≤ 104 ∨ 128 ≤ off.toNat) (fits : off.toNat + n ≤ 440) :
    readLE (holding g m vm o) (vm + off) n = readLE m (vm + off) n := by
  cases g with
  | none => rfl
  | some g =>
    refine Eq.trans ?_ (read_helped (g := some g) apart fits)
    simp only [holding, helped, Option.elim_some, withOutputs]
    iterate 3 rw [keep (by simp only [BitVec.reduceToNat]; omega) ⟨by decide, fits⟩]

/-- The engine holds the program. -/
theorem holding_words (g : ProgramWords) (m : Memory) (vm : Word) (o : Word × Word := (0, 0)) :
    readLE (holding (some g) m vm o) (vm + 384) 8 = g.ver ∧
    readLE (holding (some g) m vm o) (vm + 392) 8 = g.ptr ∧
    readLE (holding (some g) m vm o) (vm + 400) 8 = g.len ∧
    readLE (holding (some g) m vm o) (vm + 408) 8 = g.cap := by
  simp (disch := decide) only [holding, Option.elim_some, withOutputs, stored,
    DisjointRead.read_field, Scan.read_eight, and_self]

/-- The engine holds the table of the spent outputs. -/
theorem holding_outputs (g : ProgramWords) (m : Memory) (vm : Word) (o : Word × Word) :
    readLE (holding (some g) m vm o) (vm + 104) 8 = o.1 ∧
    readLE (holding (some g) m vm o) (vm + 112) 8 = o.2 ∧
    readLE (holding (some g) m vm o) (vm + 120) 8 = o.2 := by
  simp (disch := decide) only [holding, Option.elim_some, withOutputs,
    DisjointRead.read_field, Scan.read_eight, and_self]

end BtcLean.Impl.ISA.X86.NewEngine
