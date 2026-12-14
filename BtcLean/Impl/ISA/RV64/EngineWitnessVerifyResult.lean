import BtcLean.Impl.ISA.RV64.EngineWitnessVerifyReject

/-!
  # Both RV64 verification returns

  Checked claims:
  * The digest equality selects the nil return or the error
    carrying the actual failure message.
  * Reads outside the three objects modified on failure survive
    either return.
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

variable {y : State}

variable {stringScratch boxScratch : Memory}

/-- Both branches return to the dispatcher. A mismatch uses both
services, while a match performs both checked returns directly. -/
def VerifyResult (stringScratch boxScratch : Memory) (h : List UInt8)
    (key : Script.Token) (u y : State) : Prop :=
  (Hash160.hash160 key.data = h ∧ VerifyExit u y 0 0) ∨
  (Hash160.hash160 key.data ≠ h ∧ Mismatch stringScratch boxScratch u y)

/-- The actual Boolean test reaches a return in both cases.
Neither the branch nor the message is supplied by a verdict oracle. -/
theorem TestedEqual.result (test : TestedEqual m sig h signature key v s out u)
    (stringScratch boxScratch : Memory)
    (branch : EqualBranch h key u) : ∃ y, VerifyResult stringScratch boxScratch h key u y := by
  rcases branch with ⟨yes, y, exit⟩ | ⟨no, a, call⟩
  · exact ⟨y, .inl ⟨yes, exit⟩⟩
  obtain ⟨b, reply⟩ := call.reply stringScratch
  obtain ⟨c, box⟩ := reply.box test.bit test.code test.fields
  obtain ⟨back, copy⟩ := box.reply boxScratch
  obtain ⟨y, failure⟩ := copy.reject reply test
  exact ⟨y, .inr ⟨no, failure⟩⟩

/-- Either branch restores the parent dispatcher. Only a mismatch
returns a non-nil error table and copied object pointer. -/
theorem VerifyResult.returned (result : VerifyResult stringScratch boxScratch h key u y) :
    y.pc = btcdRV64DispatchOpcodeBase + 1632 ∧ y.regs 2 = dispatchBase old ∧
    y.regs 27 = 0x6000 ∧
    (if Hash160.hash160 key.data = h then y.regs 10 = 0 ∧ y.regs 11 = 0
     else y.regs 10 = btcdRV64ErrorITabBase ∧ y.regs 11 = window 5) := by
  rcases result with ⟨yes, _, pc, sp, g, _, ret⟩ | ⟨no, ⟨_, _, _, _, _, _, _, pc, sp, g, _, ret⟩, _⟩
  · exact ⟨pc, sp, g, by rw [ite_eq_left yes]; exact ret⟩
  exact ⟨pc, sp, g, by rw [ite_eq_right no]; exact ret⟩

/-- The verified return preserves every read outside scratch, spills
and the three small objects modified on failure. -/
theorem VerifyResult.read (result : VerifyResult stringScratch boxScratch h key u y)
    (lower : DisjointRead 0x7000 verifyScratch x n)
    (slots : DisjointRead serviceSlots 32 x n)
    (localFrame : DisjointRead (checkSP + 48) 24 x n)
    (obj : DisjointRead (window 5) 24 x n)
    (msg : DisjointRead (window 6) 21 x n) : readLE y.mem x n = readLE u.mem x n := by
  rcases result with ⟨_, exit⟩ | ⟨_, ⟨_, _, _, _, reply, copy, exit⟩, _⟩
  · rw [exit.2.2.2.2.1]
  rw [exit.2.2.2.2.1]
  exact copy.read reply lower slots localFrame obj msg

/-- Both original unlocking slots survive the verification return. -/
theorem VerifyResult.slots (result : VerifyResult stringScratch boxScratch h key u y) :
    PriorSlots (window 2) 2 u.mem y.mem := by
  intro j hj off fit
  have piece {a : Word} {k : Nat} (clear : DisjointRead a k (window 2) 48) :
      DisjointRead a k (StackPush.slot (window 2) j + off) 8 := by
    simpa [StackPush.slot, word] using
      (clear.field (24 * j) 24 (by omega)).field off.toNat 8 fit
  apply result.read
  all_goals apply piece; apply separate <;> decide

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
