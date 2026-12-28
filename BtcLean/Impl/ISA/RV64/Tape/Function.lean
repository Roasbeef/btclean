import BtcLean.Impl.ISA.RV64.Tape.Program
import BtcLean.Impl.ISA.RV64.Tape.Run
import BtcLean.Impl.ISA.RV64.WideLimit
import BtcLean.Impl.ISA.Tape.Extract

/-!
  # RV64 functions that compute with 64-bit words

  The kernel runs a function from its first instruction to its return. The run starts with a
  description of any legal call. A successful run gives a list of operations for the results.
  A run can also end at a given address, such as the branch at the end of a loop.

  Checked claims:
  * The function returns the values of these operations, it keeps the registers that belong to
    its caller, and it writes to its results and its stack area alone.
-/

namespace BtcLean.Impl.ISA.RV64.Tape

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Reflect (Assignment Shape Place Layout Result nth)
open BtcLean.Impl.ISA.RV64.Reflect (CodeNumeral)
open BtcLean.Impl.ISA.Tape

/-- The number of an element. -/
def position (i : Nat) : List Nat → Option Nat
  | [] => none
  | j :: rest => match i.beq j with
    | true => some 0
    | false => match position i rest with
      | some k => some (k + 1)
      | none => none

/-- The number of argument words in memory. -/
def readWords : List Object → Nat
  | [] => 0
  | o :: rest => match o.read with
    | true => o.count + readWords rest
    | false => readWords rest

/-- The register that has the same contents. -/
def twin (i : Nat) : List (Nat × Nat) → Nat
  | [] => i
  | (j, k) :: rest => match i.beq j with
    | true => k
    | false => twin i rest

/-- The contents of a register that no other register describes. -/
def ownReg (c : Callee) (i : Nat) : Content := match i with
  | 0 => .addr 0 0
  | 1 => .addr 1 0
  | i => match i.beq c.sp with
    | true => .addr 2 (8 * c.frame)
    | false => match position i c.scalars with
      | some k => .word (readWords c.objects + k)
      | none => .addr (i + 3) 0

/-- The given value of a register. -/
def given (i : Nat) : List (Nat × Nat) → Option Nat
  | [] => none
  | (j, v) :: rest => match i.beq j with
    | true => some v
    | false => given i rest

/-- The contents of a register at the start. A register with a given value has this value, so that
the run follows the branches that depend on it, such as the end of a loop. -/
def startReg (c : Callee) (i : Nat) : Content := match given (twin i c.same) c.fixed with
  | some v => .const v
  | none => ownReg c (twin i c.same)

/-- The slots of the objects at the start. The first word has the number `n`. -/
def startObjects (n : Nat) : List Object → Slots
  | [] => []
  | o :: rest => match o.read with
    | true => (List.range o.count).map (fun k => ⟨o.width k, [.word (n + k)]⟩) ::
        startObjects (n + o.count) rest
    | false => List.replicate o.count .unknown :: startObjects n rest

/-- The slots of a constant table. -/
def Pool.slots (e : Pool) : List Slot := e.row.map .whole

/-- The function gets its arguments from registers of the machine. -/
def Callee.near (c : Callee) : Bool :=
  c.objects.all (fun o => Nat.blt o.reg 32) && c.same.all fun e => Nat.blt e.2 32

/-- A function with its code. -/
structure Function extends Callee where
  /-- The machine code. -/
  code : CodeNumeral
  /-- The constant tables. -/
  pools : List Pool
  /-- The functions that it calls. -/
  callees : List Callee
  /-- The points where the two ways after a branch meet. -/
  joins : List (Nat × Nat)

namespace Function

/-- The fixed data of the run. -/
def plan (f : Function) : Plan :=
  ⟨f.shapes ++ f.pools.map Pool.shape, f.code, f.callees, f.joins⟩

/-- The state at the first instruction. -/
def start (f : Function) : View :=
  ⟨f.entry, (List.range 32).map (startReg f.toCallee),
    List.replicate f.frame .unknown :: startObjects 0 f.objects ++ f.pools.map Pool.slots⟩

/-- The objects with the results. -/
def results (f : Function) : List Object := f.objects.map fun o => { o with read := o.written }

/-- Run the function and collect its results. -/
def run (f : Function) (fuel : Nat) : Result (Log × View × List Operand) :=
  (advance f.plan fuel 0 ⟨[], readWords f.objects + f.scalars.length⟩ f.start).bind fun (t, s) =>
  (grabAll t s.slots f.results ((List.range f.objects.length).map fun k => ⟨k + 1, 0⟩)).bind
    fun (t, xs) => match f.result with
      | some i => match (s.reg i).operand with
        | some x => .ok (t, s, List.append xs [x])
        | none => .fail 60
      | none => .ok (t, s, xs)

/-- The run gives the operations and the results, and some registers have their old contents. -/
def check (f : Function) (fuel : Nat) (e : Extract) : Bool :=
  !f.entry.beq 0 && f.objects.all (fun o => Nat.ble o.tail 8) &&
      f.pools.all Pool.fine && Callee.near f.toCallee && match f.run fuel with
  | .ok (t, s, outs) => s.pc.beq 0 && decide (t.ops = e.ops) && decide (outs = e.outs) &&
      f.kept.all fun i => (s.reg i).beq (startReg f.toCallee i) && Nat.blt i 32
  | _ => false

/-- The contents of some registers as operands. -/
def operands (s : View) : List Nat → Option (List Operand)
  | [] => some []
  | i :: rest => match (s.reg i).operand, operands s rest with
    | some a, some l => some (a :: l)
    | _, _ => none

/-- Run from the entry to the address `stop`. The results are the words of the written objects and
then the contents of the registers `gives`. -/
def runTo (f : Function) (fuel stop : Nat) (gives : List Nat) :
    Result (Log × View × List Operand) :=
  (advance f.plan fuel stop ⟨[], readWords f.objects + f.scalars.length⟩ f.start).bind fun (t, s) =>
  (grabAll t s.slots f.results ((List.range f.objects.length).map fun k => ⟨k + 1, 0⟩)).bind
    fun (t, xs) => match operands s gives with
      | some ys => .ok (t, s, xs ++ ys)
      | none => .fail 61

/-- The run to `stop` gives the operations and the results, and some registers have their old
contents. -/
def checkTo (f : Function) (fuel stop : Nat) (gives : List Nat) (e : Extract) : Bool :=
  !f.entry.beq 0 && !stop.beq 0 && f.objects.all (fun o => Nat.ble o.tail 8) &&
      f.pools.all Pool.fine && Callee.near f.toCallee && match f.runTo fuel stop gives with
  | .ok (t, s, outs) => s.pc.beq stop && decide (t.ops = e.ops) && decide (outs = e.outs) &&
      f.kept.all fun i => (s.reg i).beq (startReg f.toCallee i) && Nat.blt i 32
  | _ => false

end Function

end BtcLean.Impl.ISA.RV64.Tape
