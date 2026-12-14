import BtcLean.Impl.ISA.RV64.ExecuteEqualInvoke
import BtcLean.Impl.ISA.RV64.EngineWitnessEqualLoaded

/-!
  # RV64 stack frames at the equality comparison

  Checked claims:
  * Both linked pops remove one item each from the same stack.
  * The second pop retains the first slice's pointer and length.
  * Only the handler frames and the depth word can change.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {m : Memory} {u back : State}

open BtcLean.Impl.ISA.Scan (Framed)

variable {t w : State}

variable {v s out : State}

variable {heap : Memory} {n : Nat}

variable {a b c q z : State} {x : Word}

/-- The wrapper's stack starts 48 bytes below the dispatcher. -/
def verifySP : Word := dispatchBase old + (-48)

/-- The two-pop handler uses another 120 bytes. -/
def equalSP : Word := verifySP + (-120)

/-- Both nipN calls share the area below the two-pop handler. -/
def nipSP : Word := equalSP + (-136)

/-- The wrapper spills its own link, nil data, record and engine. -/
def verifyFrame (m : Memory) : Memory :=
  verifySpills m verifySP (btcdRV64DispatchOpcodeBase + 1632)
    (record btcdRV64OpcodesBase 136) 0 (window 0)

/-- The two-pop handler establishes its saved link and receiver. -/
def equalFrame (m : Memory) : Memory :=
  equalSpills (verifyFrame m) equalSP (btcdRV64OpcodeEqualVerifyBase + 54) (window 0)

/-- The first removal leaves three items. -/
def afterCommitment (m : Memory) : Memory :=
  nippedAt (equalFrame m) nipSP (window 0 + 288) (btcdRV64OpcodeEqualBase + 64) 3

/-- The pointer and length of the first operand occupy the two spill words. -/
def beforeDigestPop (m : Memory) : Memory :=
  equalSaved (afterCommitment m) equalSP 0x9003 20

/-- The second removal leaves the two scriptSig items. -/
def afterDigestPop (m : Memory) : Memory :=
  nippedAt (beforeDigestPop m) nipSP (window 0 + 288) (btcdRV64OpcodeEqualBase + 82) 2

/-- The first pop can recover the pointer to the main stack. -/
theorem commitmentStack (m : Memory) :
    readLE (afterCommitment m) (equalSP + 112) 8 = window 0 + 288 := by
  unfold afterCommitment nippedAt equalFrame equalSpills
  rw [DisjointRead.read_store, DisjointRead.read_store, Scan.read_eight] <;>
    apply separate <;> decide

/-- After both removals the first pointer and length are available
and the depth is exactly two. -/
theorem compareFields (m : Memory) :
    readLE (afterDigestPop m) (equalSP + 80) 8 = 20 ∧
    readLE (afterDigestPop m) (equalSP + 104) 8 = 0x9003 ∧
    readLE (afterDigestPop m) (window 0 + 288 + 8) 8 = 2 := by
  unfold afterDigestPop nippedAt beforeDigestPop equalSaved
  refine ⟨?_, ?_, Scan.read_eight ..⟩
  · rw [DisjointRead.read_store, DisjointRead.read_store, DisjointRead.read_store,
      Scan.read_eight] <;> apply separate <;> decide
  · rw [DisjointRead.read_store, DisjointRead.read_store, Scan.read_eight] <;>
      apply separate <;> decide

/-- The wrapper only changes the link and spill area. -/
theorem verifyFramed (m : Memory) : Framed m (verifyFrame m) verifySP 96 := by
  unfold verifyFrame verifySpills
  iterate 4 apply Framed.write (by decide)
  exact fun _ _ _ => rfl

/-- Outside the scratch and spill range both prologues preserve memory. -/
theorem equalFramed (m : Memory) : Framed m (equalFrame m) nipSP 352 := by
  have localWrites : Framed (verifyFrame m) (equalFrame m) equalSP 168 := by
    unfold equalFrame equalSpills
    iterate 3 apply Framed.write (by decide)
    exact fun _ _ _ => rfl
  intro a n away
  exact (localWrites a n (away.storeField 136 168 (by decide))).trans
    (verifyFramed m a n (away.storeField 256 96 (by decide)))

/-- Both the first pop and the second call setup preserve reads
away from the scratch range and the depth word. -/
theorem beforeDigestRead (m : Memory) {a : Word} {n : Nat}
    (away : DisjointRead nipSP 352 a n)
    (apart : DisjointRead (window 0 + 288 + 8) 8 a n) :
    readLE (beforeDigestPop m) a n = readLE m a n := by
  have localWrites : Framed (afterCommitment m) (beforeDigestPop m) equalSP 120 := by
    unfold beforeDigestPop equalSaved
    iterate 2 apply Framed.write (by decide)
    exact fun _ _ _ => rfl
  rw [localWrites a n (away.storeField 136 120 (by decide))]
  unfold afterCommitment nippedAt
  rw [apart.read_store]
  exact ((away.storeField 0 8 (by decide)).read_store _ _).trans (equalFramed m a n away)

/-- The second actual pop sees the main depth left by the first. -/
theorem beforeDigestDepth (m : Memory) :
    readLE (beforeDigestPop m) (window 0 + 288 + 8) 8 = word 3 := by
  unfold beforeDigestPop equalSaved afterCommitment nippedAt
  rw [DisjointRead.read_store, DisjointRead.read_store, Scan.read_eight] <;>
    apply separate <;> decide

/-- Neither removal changes the operand data or the stack array. -/
theorem afterDigestRead (m : Memory) {a : Word} {n : Nat}
    (away : DisjointRead nipSP 352 a n)
    (apart : DisjointRead (window 0 + 288 + 8) 8 a n) :
    readLE (afterDigestPop m) a n = readLE m a n := by
  unfold afterDigestPop nippedAt
  rw [apart.read_store]
  exact ((away.storeField 0 8 (by decide)).read_store _ _).trans (beforeDigestRead m away apart)


end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
