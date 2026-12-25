import BtcLean.Impl.ISA.RV64.ScriptHashEntered

/-!
  # The state at the first opcode of a redeem script on RV64

  Execute has run both scripts of a P2SH input and the redeem script hashes to
  the commitment. This record lists what the proofs of the redeem scripts use.
  It contains no theorem.
-/

namespace BtcLean.Impl.ISA.RV64.ScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.RV64.NewEngine

/-- Execute started at the memory `m` with the inputs `I`. The switch to the
redeem script started at `heap` with the inputs `J`, and `now` is the memory at
its end. The tokens `items` were pushed below the redeem script. -/
structure Arrived (p : Permissions) (H : GoHeap) (I J : Word → Prop) (m heap now : Memory)
    (old g vm arr main ra data cap q : Word) (redeem : List UInt8) (items : List Script.Token)
    (depth rest : Nat) (t : State) : Prop where
  /-- The inputs are still inputs. -/
  wide : ∀ x, I x → J x
  /-- They are unchanged. -/
  frame : GoFrame p H ⟨base old, depth, 392⟩ g I m heap
  /-- The engine is at the first opcode. -/
  entered : Entered p H J heap now old g vm arr main ra data cap q redeem depth items.length t
  /-- The redeem script. -/
  script : ParseInput p J heap old g data cap redeem
  /-- The fields of the engine that no opcode changes. -/
  field : ∀ off n, off + n ≤ 104 ∨ 384 ≤ off ∧ off + n ≤ 440 →
    readLE heap (vm + word off) n = readLE m (vm + word off) n
  /-- The saved items. -/
  item : ∀ j (hj : j < items.length), ∃ ptr c,
    SliceAt heap (q + word (24 * j)) ptr (word items[j].data.length) (word c) ∧
    (Span J ptr items[j].data.length ∧ Span p.readable ptr items[j].data.length ∧
      ∀ i (hi : i < items[j].data.length), heap (ptr + word i) = items[j].data[i].toBitVec) ∧
    items[j].data.length ≤ 520 ∧ items[j].data.length ≤ c ∧ c < 2 ^ 63
  /-- The heap has room for the rest of the run. -/
  room : rest ≤ H.room now

end BtcLean.Impl.ISA.RV64.ScriptHash
