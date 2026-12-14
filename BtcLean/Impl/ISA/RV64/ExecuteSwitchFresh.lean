import BtcLean.Impl.ISA.RV64.ExecuteSwitchCopy
import BtcLean.Impl.ISA.RV64.ExecuteSwitchTemp

/-!
  # The fields installed by the locking tokenizer copy

  Checked claims:
  * The copy initializes the locking script slice, cursor, ordinal and error fields.
  * All writes are confined to the tokenizer.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word}
  {old sp vm pair script cap main alt ra g data : Word} {s t : State}
  {live protect : Word → Prop} {respond : State → Option State}
  {bytes rest : List UInt8} {i n d pos ordinal count : Nat} {token next : Script.Token}
  {capacity len sigCap index : Word} {step u w : State}
  {tokens : List Script.Token} {out : Memory} {pk : List UInt8}

/-- Step copies the 88-byte temporary with eleven linked word stores. -/
def installed (m : Memory) (sp vm : Word) : Memory :=
  copyWords [40, 48, 56, 64, 72, 80] (copyWords [0, 8, 16, 24, 32] m sp vm) sp vm

/-- The tokenizer is the only changed region in the engine. -/
theorem installed_framed (m : Memory) (sp vm : Word) :
    Framed m (installed m sp vm) vm 440 := by
  simp only [installed, copyWords, List.foldl_cons, List.foldl_nil]
  iterate 11
    apply Framed.write
    · decide
  exact fun _ _ _ => rfl

private theorem lowMinusOne (m : Memory) (a : Word) :
    (readLE (storeLE 8 m a 0xffffffff) a 4).truncate 32 = -1 := by
  have addr (i : Nat) : a + BitVec.ofNat 64 i - a = BitVec.ofNat 64 i := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel]
  simp (config := { decide := true }) only [readLE, storeLE, addr, ↓reduceIte]

private theorem front
    (m : Memory) (sp vm data len cap : Word) :
    let head := copyWords [0, 8, 16, 24, 32] (readyTemporary m sp data len cap) sp vm
    readLE head (vm + 176) 8 = data ∧ readLE head (vm + 184) 8 = len ∧
    readLE head (vm + 192) 8 = cap ∧ readLE head (vm + 204) 4 = 0 ∧
    (readLE head (vm + 208) 4).truncate 32 = -1 := by
  have empty := readyTemporary_zero m sp data len cap
  have ordinal := readyTemporary_ordinal m sp data len cap
  have high (mem : Memory) := Scan.high_zero mem (vm + 200)
  have low := lowMinusOne
  simp only [BitVec.add_assoc, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd] at empty ordinal high low
  simp (disch := decide) only [copyWords, List.foldl_cons, List.foldl_nil, BitVec.reduceAdd,
    BitVec.ofNat_eq_ofNat, DisjointRead.read_field, Scan.read_eight, empty, ordinal, high, low]
  all_goals
    simp (disch := decide) only [readyTemporary, temporary, BitVec.ofNat_eq_ofNat,
      DisjointRead.read_field, Scan.read_eight, and_self]

/-- The copy of the temporary touches only the embedded tokenizer. -/
theorem installed_only (m : Memory) (sp vm : Word) :
    Framed m (installed m sp vm) (vm + 176) 88 := by
  simp only [installed, copyWords, List.foldl_cons, List.foldl_nil, ← BitVec.add_assoc]
  iterate 11
    apply Framed.write
    · decide
  exact fun _ _ _ => rfl

/-- The fresh tokenizer reads the original slice, zero cursor, negative
initial ordinal and nil error at the last instruction of the copy. -/
theorem installed_fresh (m : Memory) (sp vm data len cap : Word)
    (sep : DisjointRead vm 440 sp 296) :
    Scan.Fresh (installed (readyTemporary m sp data len cap) sp vm)
      (vm + 176) data len cap := by
  let start := readyTemporary m sp data len cap
  let head := copyWords [0, 8, 16, 24, 32] start sp vm
  have partialFrame : Framed start head vm 440 := by
    simp only [head, copyWords, List.foldl_cons, List.foldl_nil]
    iterate 5
      apply Framed.write
      · decide
    exact fun _ _ _ => rfl
  have finalWords (off : Word) (which : off = 192 ∨ off = 200) :
      readLE head (sp + off) 8 = 0 := by
    rw [partialFrame _ _ (by rcases which with rfl | rfl <;> exact sep.field _ _ (by decide))]
    rcases which with rfl | rfl <;>
      simp (disch := decide) only [start, readyTemporary, temporary, DisjointRead.read_field,
        Scan.read_eight]
  change Scan.Fresh (copyWords [40, 48, 56, 64, 72, 80] head sp vm)
    (vm + 176) data len cap
  simp (disch := decide) only [Scan.Fresh, copyWords, List.foldl_cons, List.foldl_nil,
    BitVec.add_assoc, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd, DisjointRead.read_field,
    Scan.read_eight]
  obtain ⟨a, b, c, d, e⟩ := front m sp vm data len cap
  exact ⟨a, b, c, d, e, finalWords 192 (.inl rfl), finalWords 200 (.inr rfl)⟩

end BtcLean.Impl.ISA.RV64.Execute
