import BtcLean.Impl.ISA.Spend.SequenceFour
import BtcLean.Impl.ISA.Spend.PositiveExample
import BtcLean.Script.Interpreter.Properties

/-!
  # Four-way checks at the script, payload and stack limits

  Use the last of three inputs so that slot zero cannot stand in
  for the selected input. Its scriptSig is empty. The other two
  scriptSigs are nonempty. Only the last coin's locking bytes vary.

  Checked claims:
  * The full 10,000-byte script with 1,000 true pushes accepts.
  * Push 1,001 rejects even when all the payloads are true.
  * A 520-byte negative zero rejects after the reader grows twice.
-/

namespace BtcLean.Impl.ISA.Spend.SequenceBoundary

-- The boundary fixtures have as many as 10,000 literal bytes.
set_option maxRecDepth 32768

open SequenceFixture
open PositiveExample (input locking)

private def other (vout : UInt32) : TxIn :=
  ⟨⟨1, vout⟩, ⟨⟨[0], by decide⟩⟩, 0xffffffff⟩

/-- Only input two has an empty scriptSig. -/
def tx : Tx :=
  .legacy ⟨1, ⟨[other 1, other 2, input], by decide⟩,
    ⟨[⟨5000, locking⟩], by decide⟩, 0⟩ (by decide)

/-- The last input spends the variable locking script. -/
def coin (bytes : List UInt8) (small : bytes.length ≤ 10000) : Coin :=
  ⟨⟨1000, ⟨⟨bytes, by omega⟩⟩⟩, ⟨1, false⟩⟩

/-- Only the last of the three coins carries the script under test. -/
def coins (bytes : List UInt8) (small : bytes.length ≤ 10000) : List Coin :=
  [⟨⟨2000, locking⟩, ⟨1, false⟩⟩, ⟨⟨3000, locking⟩, ⟨1, false⟩⟩, coin bytes small]

/-- The independent check and all four machines return the expected bit. -/
def Checked (bytes : List UInt8) (tokens : List Script.Token) (expected : Bool) : Prop :=
  ∃ small : bytes.length ≤ 10000,
    Script.scriptCheck .none (coins bytes small) 2 tx = expected ∧
    FourRuns 2 3 bytes tokens expected

private theorem check {bytes : List UInt8} {tokens : List Script.Token} {expected : Bool}
    (seq : PushSequence bytes tokens) (small : bytes.length ≤ 10000)
    (nonempty : 0 < bytes.length) (limit : tokens.length ≤ 1001)
    (value : (decide (tokens.length ≤ 1000) && pushTruth tokens) = expected) :
    Checked bytes tokens expected := by
  obtain ⟨eq, runs⟩ := agree_four (tx := tx) (coins := coins bytes small) (i := 2)
    (input := input) (coin := coin bytes small) (by decide) rfl rfl rfl rfl rfl
    seq small nonempty limit
  rw [eq, value] at runs
  exact ⟨small, eq.trans value, runs⟩

private theorem repeated {k : Nat} {op : UInt8} (n : Nat)
    (pos : 0 < k) (bound : k ≤ 520)
    (read : Script.Token.read op (List.replicate k op) =
      some (⟨op, List.replicate k op⟩, [])) :
    PushSequence (List.replicate (n * (k + 1)) op)
      (List.replicate n ⟨op, List.replicate k op⟩) := by
  induction n with
  | zero => simp [PushSequence.nil]
  | succ n ih =>
    rw [Nat.succ_mul, Nat.add_comm, List.replicate_add, List.replicate_succ,
      List.cons_append, List.replicate_succ]
    exact .cons (Script.Interpreter.Token.read_append read) (by simpa using pos)
      (by simpa using bound) ih

/-- Each of the 1,000 nine-byte pushes consumes ten bytes. The
exact 10,000-byte program accepts on all four machines. -/
theorem capacity :
    Checked (List.replicate 10000 9) (List.replicate 1000 ⟨9, List.replicate 9 9⟩) true := by
  apply check (repeated (k := 9) (op := 9) 1000 (by decide) (by decide) (by decide +kernel))
    (by simp) (by simp) (by simp)
  simp only [List.length_replicate, pushTruth, List.map_replicate, List.reverse_replicate]
  rw [List.replicate_succ]
  decide

/-- All 1,001 items are true, but the excess push rejects. -/
theorem excess :
    Checked (List.replicate 2002 1) (List.replicate 1001 ⟨1, [1]⟩) false := by
  apply check (repeated (k := 1) (op := 1) 1001 (by decide) (by decide) (by decide +kernel))
    (by simp) (by simp) (by simp)
  simp

/-- The script grows the reader from one byte to two, then to
520 bytes. The sign bit alone in the final byte is false. -/
theorem negativeZero :
    Checked ([1, 255, 76, 2, 255, 255, 77, 8, 2] ++ List.replicate 519 0 ++ [128])
      [⟨1, [255]⟩, ⟨76, [255, 255]⟩, ⟨77, List.replicate 519 0 ++ [128]⟩] false := by
  refine check ?_ (by simp) (by simp) (by decide) ?_
  · apply PushSequence.cons (rest := [76, 2, 255, 255, 77, 8, 2] ++ List.replicate 519 0 ++ [128])
      (by decide +kernel) (by decide) (by decide)
    apply PushSequence.cons (rest := [77, 8, 2] ++ List.replicate 519 0 ++ [128])
      (by decide +kernel) (by decide) (by decide)
    exact .cons (rest := []) (by decide +kernel) (by simp) (by simp) .nil
  · simpa [pushTruth] using Script.castToBool_negative_zero 519

end BtcLean.Impl.ISA.Spend.SequenceBoundary
