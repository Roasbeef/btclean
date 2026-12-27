import BtcLean.Impl.ISA.LoopScript
import BtcLean.Impl.ISA.RV64.WitnessStartRestocked

/-!
  # verifyWitnessProgram has returned nil for a long witness on RV64
-/

namespace BtcLean.Impl.ISA.RV64.WitnessStart

open BtcLean.Impl.Btcd.RiscV (State Word)
open BtcLean.Impl.ISA.Loop (ScriptAt Stacked)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The function has returned nil. The list of scripts has the entry `script`, and the main stack
holds `rest` in a table of `rows` rows at `main`. -/
structure LongStarted (A : Ask) (J : Word → Prop) (cost : Nat) (script : List UInt8) (arr : Word)
    (capacity : Nat) (text : Word) (size : Nat) (rest : List Item) (main : Word) (rows : Nat)
    (t : State) : Prop where
  /-- The caller continues. -/
  place : t.pc = A.link ∧ t.regs 2 = A.f + word 384 ∧ t.regs 27 = A.G.g
  /-- The answer is nil. -/
  nil : t.regs 10 = 0
  /-- The memory. -/
  change : Restocked A J cost main rows t.mem
  /-- The header of the list. -/
  header : NewEngine.SliceAt t.mem (A.G.vm + 128) arr (word (A.count + 1)) (word capacity)
  /-- The new entry. -/
  entry : ScriptAt A.G.p (fun x => A.G.I x ∨ J x) t.mem arr A.count text size script
  /-- The rows and the script lie outside of the header of the list. -/
  away : (∀ i < 24 * (A.count + 1), Outside [(A.G.vm + 128, 24)] (arr + word i)) ∧
    ∀ i < script.length, Outside [(A.G.vm + 128, 24)] (text + word i)
  /-- The main stack. -/
  stack : Stacked A.G.p (fun x => A.G.I x ∨ J x) t.mem (A.G.vm + 296) main rows rest
  /-- Its table has room for the items, but not much more. -/
  room : rest.length ≤ rows ∧ rows ≤ 1003 + 2 * rest.length

end BtcLean.Impl.ISA.RV64.WitnessStart
