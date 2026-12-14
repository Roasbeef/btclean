import BtcLean.Impl.ISA.RV64.ExecuteCheckSigEnter
import BtcLean.Impl.ISA.RV64.EngineWitnessCheckSigLoaded

/-!
  # The RV64 CHECKSIG frame and stack-depth writes

  Checked claims:
  * The guarded handler frame saves the received engine and link.
  * Both pops and the key spills change only the reserved stack
    interval and the main stack depth.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}
  {m heap : Memory} {z a s t u v w out : State} {x : Word} {n : Nat}

open BtcLean.Impl.ISA.Scan (Framed)

/-- The signature handler reserves 1,056 bytes below the dispatcher. -/
def checkSigSP : Word := dispatchBase old + (-1056)

/-- The two nipN calls share a 136-byte frame below the handler. -/
def checkSigPopSP : Word := checkSigSP + (-136)

/-- The prologue records its link and the engine and stack pointers. -/
def checkFrame (m : Memory) : Memory :=
  checkSpills m checkSigSP (btcdRV64DispatchOpcodeBase + 2760) (window 0)

/-- The stack holds the signature alone after the first return. -/
def afterKey (m : Memory) : Memory :=
  nippedAt (checkFrame m) checkSigPopSP (window 0 + 288) (btcdRV64OpcodeCheckSigBase + 72) 1

/-- The key slice is saved in full before looking up the signature. -/
def beforeSignature (m : Memory) (ptr len cap : Word) : Memory :=
  keySaved (afterKey m) checkSigSP ptr len cap

/-- The second indexed removal leaves an empty stack. -/
def afterSignature (m : Memory) (ptr len cap : Word) : Memory :=
  nippedAt (beforeSignature m ptr len cap) checkSigPopSP (window 0 + 288)
    (btcdRV64OpcodeCheckSigBase + 94) 0

/-- The prologue writes inside the handler's frame and argument slots. -/
theorem checkSigFramed (m : Memory) : Framed m (checkFrame m) checkSigPopSP 1240 := by
  have localWrites : Framed m (checkFrame m) checkSigSP 1104 := by
    unfold checkFrame checkSpills
    iterate 3 apply Framed.write (by decide)
    exact fun _ _ _ => rfl
  exact fun a k dis => localWrites a k (dis.storeField 136 1104 (by decide))

/-- The first return leaves the receiver's stack address in its saved slot. -/
theorem afterKey_stack (m : Memory) :
    readLE (afterKey m) (checkSigSP + 720) 8 = window 0 + 288 := by
  unfold afterKey nippedAt checkFrame checkSpills
  rw [DisjointRead.read_store, DisjointRead.read_store, Scan.read_eight] <;>
    apply separate <;> decide

variable {ptr len cap : Word}

/-- The second pop receives a depth of one. -/
theorem beforeSignature_depth (m : Memory) :
    readLE (beforeSignature m ptr len cap) (window 0 + 288 + 8) 8 = word 1 := by
  unfold beforeSignature keySaved afterKey nippedAt
  rw [DisjointRead.read_store, DisjointRead.read_store, DisjointRead.read_store,
    Scan.read_eight] <;> apply separate <;> decide

/-- The three saved key words and the first pop leave all reads
outside the two stack frames, argument slots and depth unchanged. -/
theorem beforeSignature_read (m : Memory)
    (away : DisjointRead checkSigPopSP 1240 x n) (depth : DisjointRead (window 0 + 296) 8 x n) :
    readLE (beforeSignature m ptr len cap) x n = readLE m x n := by
  have localWrites : Framed (afterKey m) (beforeSignature m ptr len cap) checkSigSP 1056 := by
    unfold beforeSignature keySaved
    iterate 3 apply Framed.write (by decide)
    exact fun _ _ _ => rfl
  rw [localWrites x n (away.storeField 136 1056 (by decide))]
  unfold afterKey nippedAt
  rw [show window 0 + 288 + 8 = window 0 + 296 from rfl, depth.read_store]
  exact ((away.storeField 0 8 (by decide)).read_store _ _).trans (checkSigFramed m x n away)

/-- The second pop changes only the same two regions. -/
theorem afterSignature_read (m : Memory)
    (away : DisjointRead checkSigPopSP 1240 x n) (depth : DisjointRead (window 0 + 296) 8 x n) :
    readLE (afterSignature m ptr len cap) x n = readLE m x n := by
  unfold afterSignature nippedAt
  rw [show window 0 + 288 + 8 = window 0 + 296 from rfl, depth.read_store]
  exact ((away.storeField 0 8 (by decide)).read_store _ _).trans
    (beforeSignature_read m away depth)

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
