import BtcLean.Impl.ISA.X86.InterpreterThrows

/-!
  # The loop and a number that is too long on x86-64

  A proof of a handler for all operands has two parts: one for the results
  of the reference without this error, and one for this error. The second
  part needs the assumption about the C++ exception runtime.

  Checked claims:
  * `OpcodeRunIf.whole`: both parts together give the contract of the loop
    without a condition on the operands.
  * `StackThrows.opcode`: a proof about the main stack is enough for the
    second part.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Spend (Special Signing handle)
open BtcLean.Impl.ISA.X86.CheckSig
open BtcLean.Script (Context ExecState Opcode SpendContext)
open BtcLean.Secp256k1 (Point)

/-- In the call `E` the handler of the opcode `op` fails like the reference
if the reference ends with the error for a bad number. -/
def OpcodeThrows (p : Permissions) (H : Heap (Data p)) (lib : Library) (S : Word × Nat)
    (base start : Memory) (fs : Word) (E : EvalCall) (c : Context) (mine : List (Word × Nat))
    (cost : Nat) (op : UInt8) : Prop :=
  ∀ ⦃k : Nat⦄ ⦃data : List UInt8⦄ ⦃next : Nat⦄ ⦃s : ExecState⦄ ⦃L : Layout⦄ ⦃u : State⦄
    ⦃post : State → Prop⦄,
    AtHandler H S base start fs E mine (k + cost) op data next s L u →
    handle c op data next s = .error .invalidNumber →
    Handled p H lib post S base start fs E mine k (.error .invalidNumber) → Served p lib post u

variable {p : Permissions} {H : Heap (Data p)} {F : Flight H} {lib : Library} {S : Word × Nat}
  {base start : Memory} {fs table tx cache : Word} {E : EvalCall} {ctx : SpendContext}
  {c : Context} {encode : Point → Vector UInt8 64} {pair : Nat → Nat → Vector UInt8 64}
  {mine : List (Word × Nat)} {cost cost' : Nat} {op : UInt8} {long : Prop}

/-- The contract of the loop without a condition on the operands. -/
theorem OpcodeRunIf.whole (runs : OpcodeRun p H lib S base start fs E c mine cost op)
    (throws : OpcodeThrows p H lib S base start fs E c mine cost op) :
    OpcodeRunIf long p H lib S base start fs E c mine cost op := by
  intro k data next s L u post at_ _ done
  by_cases bad : handle c op data next s = .error .invalidNumber
  · exact throws at_ bad (bad ▸ done)
  · exact runs at_ bad done

/-- A handler may make fewer requests than allowed. -/
theorem OpcodeThrows.more (throws : OpcodeThrows p H lib S base start fs E c mine cost op)
    (le : cost ≤ cost') : OpcodeThrows p H lib S base start fs E c mine cost' op := by
  intro k data next s L u post at_ bad done
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le le
  refine throws (k := k) { at_ with between := Between.fewer (j := j) ?_ } bad done
  rw [Nat.add_assoc]
  exact at_.between

/-- A proof about the main stack is enough. -/
theorem StackThrows.opcode (throws : StackThrows op) (plain : ¬Special (Opcode.ofByte op))
    (unsigned : ¬Signing (Opcode.ofByte op)) (throwing : Throwing p H F lib S base)
    (around : EvalAround p H lib S base start fs E table tx cache ctx c encode pair) :
    OpcodeThrows p H lib S base start fs E c mine 3 op := by
  intro k data next s L u post at_ bad done
  refine from_stack (known := (· = .error .invalidNumber)) plain (absurd · unsigned) around at_
    (fun around at_ bad done => throws throwing around at_ bad ?_) bad (bad ▸ done)
  rw [bad] at done
  exact done

/-- A result other than this error needs no second part. -/
theorem OpcodeThrows.of_ne
    (other : ∀ data next s, handle c op data next s ≠ .error .invalidNumber) :
    OpcodeThrows p H lib S base start fs E c mine cost op :=
  fun _ _ _ _ _ _ _ _ bad _ => absurd bad (other _ _ _)

end BtcLean.Impl.ISA.X86.Interpreter
