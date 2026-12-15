import BtcLean.Impl.ISA.X86.EngineWitnessFindDecision

/-!
  # The x86-64 output header during prefix comparison

  Checked claims:
  * The three prefix-test stores preserve the 25-byte output
    buffer and its saved header.
  * After either comparison path all six local fields are available.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment old live window separate outside initial)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

open BtcLean.Impl.ISA.RV64.NewEngine (Loaded SliceAt)

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {v out : State} {m : Memory}

open BtcLean.Impl.Btcd.RiscV (storeLE readLE_store64)
open BtcLean.Impl.ISA.Scan (Framed)

open BtcLean.Impl.ISA.RV64.EngineWitness (prior priorSpan)

variable {z s t u w y result : State} {left right heap : Memory}

variable {body : TxBody} {input : TxIn}

variable {method : UInt8} {b d q r a c p e : State} {scratch temp : Memory}
open BtcLean.Impl.ISA.RV64.EngineWitness (low interval)
open BtcLean.Impl.ISA.RV64 (Span)

variable {x j l k g o : State} {sp ptr ra : Word} {n : Nat}

variable {dest z1 z2 z3 : State} {bytes : List UInt8}

variable {f v1 v2 : State} {idx cut : Nat} {output : List UInt8} {changed : Bool}

variable {len : Nat}

/-- The retained output has a fixed pointer, current length and the
full 25-byte capacity. -/
def FindHeader (len : Nat) (m : Memory) : Prop :=
  readLE m (findSP + 56) 8 = word len ∧ readLE m (findSP + 64) 8 = 25 ∧
    readLE m (findSP + 104) 8 = deletedPtr

/-- All three caller stores fit in the measured frame below saved BP. -/
theorem findTestFrame {flag : Word} :
    Framed m (findTestSaved m findSP idx flag) (findSP - 8) 128 := by
  unfold findTestSaved
  rw [show findSP + 72 = findSP - 8 + 80 by decide,
    show findSP + 55 = findSP - 8 + 63 by decide,
    show findSP + 96 = findSP - 8 + 104 by decide]
  iterate 3 apply Framed.write (by decide)
  exact fun _ _ _ => rfl

/-- The checked stores save the current cut, change flag and remaining
byte count without altering the three fields of the output header. -/
theorem FindHeader.test (header : FindHeader len m) :
    FindLocals idx len changed (findTestSaved m findSP idx (if changed then 1 else 0)) := by
  unfold FindLocals findTestSaved
  simp (disch := exact separate (by decide) (by decide) (by decide)) only
    [DisjointRead.read_store, readLE_store64, header.1, header.2.1, header.2.2, and_true]
  rw [BtcLean.Impl.Btcd.RiscV.readByte]
  cases changed <;> rfl

/-- A repeated comparison uses the same retained output. -/
theorem FindLocals.header (saved : FindLocals idx len changed m) : FindHeader len m :=
  ⟨saved.2.1, saved.2.2.1, saved.2.2.2.2.2⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
