import BtcLean.Impl.ISA.X86.EngineWitnessVerifierPrior
import BtcLean.Impl.ISA.X86.ExecuteVerifierView

/-!
  # The returned x86-64 verifier arguments

  Checked claims:
  * The record holds the exact signature twice with different lengths,
    alongside the selected receiver, key, locking script and method.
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

variable {method : UInt8} {b : State}


/-- The four slice headers start at offsets 8, 32, 56 and 80 in the
record. Both signature slices have exactly the same backing capacity. -/
def VerifierFields (out : State) (heap : Memory) (base : Word) (method : Word) : Prop :=
  readLE heap base 8 = out.regs 9 ∧
  SliceAt heap (base + 8) (out.regs 7) (out.regs 6) (out.regs 8) ∧
  SliceAt heap (base + 32) (out.regs 7) (out.regs 6 + -1) (out.regs 8) ∧
  SliceAt heap (base + 56) (out.regs 0) (out.regs 3) (out.regs 1) ∧
  SliceAt heap (base + 80) 0x9000 25 25 ∧
  (readLE heap (base + 104) 4).truncate 32 = method.truncate 32

/-- On the successful branch every stored word is the measured
argument, including the original receiver and script bounds. -/
theorem VerifierSelected.fieldsWith (choice : VerifierSelected out w y)
    (run : ParseReturned out u w method signature key)
    (path : ParserPath v out) (engine : out.regs 9 = window 0)
    (ok : y.regs 3 = 0) :
    VerifierFields out (recordResult y.mem parserFrame y.regs true)
      (parserFrame + 80) (y.regs 0) := by
  have arm := choice.arm
  rw [ite_eq_left (choice.values.2.symm.trans ok)] at arm
  obtain ⟨_, vm, script, len, cap, n, short, room⟩ := arm
  obtain ⟨a, b, c, d, _⟩ := choice.savedWith run path
  obtain ⟨e, p, count, size, q, reduced, capacity, pk, k, max, data, l, z, method⟩ :=
    recordWords y.mem parserFrame y.regs
  rw [vm, ← engine] at e
  rw [d] at p q
  rw [n] at count
  rw [room] at size capacity
  rw [short] at reduced
  rw [a] at pk
  rw [b] at k
  rw [c] at max
  rw [script] at data
  rw [len] at l
  rw [cap] at z
  simp only [VerifierFields, SliceAt, BitVec.add_assoc, BitVec.reduceAdd]
  exact ⟨e, ⟨p, count, size⟩, ⟨q, reduced, capacity⟩, ⟨pk, k, max⟩, ⟨data, l, z⟩, method⟩

/-- The original clear-flag parser entry supplies the successful record words. -/
theorem VerifierSelected.fields (choice : VerifierSelected out w y)
    (run : ParseReturned out u w method signature key)
    (entry : ParserEntry m body i sig h signature key s v out)
    (ok : y.regs 3 = 0) :
    VerifierFields out (recordResult y.mem parserFrame y.regs true)
      (parserFrame + 80) (y.regs 0) :=
  choice.fieldsWith run entry.path entry.engine ok

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
