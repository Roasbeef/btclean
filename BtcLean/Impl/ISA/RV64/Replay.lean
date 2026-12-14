import BtcLean.Impl.Btcd.RiscV.Machine
import Std.Data.HashMap.Lemmas

/-!
  # Concrete RV64 replay with a finite map of writes

  The architectural memory is a function. Repeated stores build
  a chain of tests that instruction fetch must search on every
  step. Here each byte address keeps only its latest value. Code
  and data use the same lookup, including after a code write.

  Checked claims:
  * Initializing the map leaves the entire machine state unchanged.
  * Every cached step projects to the ordinary architectural step,
    including decode failure and stores that wrap at the address limit.
-/

namespace BtcLean.Impl.ISA.RV64

open BtcLean.Impl.Btcd.RiscV

/-- A replay state stores the original memory and the most recent
byte at each address written since initialization. -/
structure Replay where
  /-- The current program counter. -/
  pc : Word
  /-- The architectural register file. -/
  regs : Nat → Word
  /-- The original memory, shared by code and data. -/
  original : Memory
  /-- The latest byte written at each modified address. -/
  writes : Std.HashMap Word (BitVec 8)

namespace Replay

private abbrev Writes := Std.HashMap Word (BitVec 8)

private def read (m : Memory) (w : Writes) (a : Word) : BitVec 8 :=
  match w[a]? with
  | some b => b
  | none => m a

private def write (w : Writes) (a v : Word) : Nat → Writes
  | 0 => w
  | n + 1 => (write w a v n).insert (a + BitVec.ofNat 64 n) ((v >>> (8 * n)).truncate 8)

private theorem read_write (m : Memory) (w : Writes) (a v : Word) (n : Nat) (bound : n ≤ 2 ^ 64) :
    read m (write w a v n) = storeLE n (read m w) a v := by
  induction n with
  | zero =>
    funext p
    simp [write, storeLE]
  | succ n ih =>
    funext p
    have key : a + BitVec.ofNat 64 n = p ↔ (p - a).toNat = n := by
      rw [BitVec.add_comm, ← BitVec.eq_sub_iff_add_eq, eq_comm, ← BitVec.toNat_inj,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    by_cases last : (p - a).toNat = n
    · simp [read, write, key.mpr last, storeLE, last]
    have same : read m (write w a v (n + 1)) p = read m (write w a v n) p := by
      simp only [read, write, Std.HashMap.getElem?_insert, beq_iff_eq, key, ite_eq_right last]
    rw [same, ih (by omega)]
    simp only [storeLE, show ((p - a).toNat < n + 1) = ((p - a).toNat < n) by
      exact propext (by omega)]

/-- Begin a replay from an arbitrary architectural state. -/
def start (s : State) : Replay := ⟨s.pc, s.regs, s.mem, ∅⟩

/-- Read the registers and full byte memory of a replay state. -/
def state (s : Replay) : State := ⟨s.pc, s.regs, read s.original s.writes⟩

/-- The initial replay state denotes exactly the input state. -/
theorem state_start (s : State) : (start s).state = s := by
  have empty : read s.mem ∅ = s.mem := by
    funext p
    simp [read]
  simp [start, state, empty]

private def executeCached (s : Replay) (op : Instruction) (width : Nat) : Replay :=
  let t := execute op width s.state
  let store := fun a b v => write s.writes (reg s.regs a + v) (reg s.regs b)
  let w := match op with
    | .sb a b v => store a b v 1
    | .sh a b v => store a b v 2
    | .sw a b v => store a b v 4
    | .sd a b v => store a b v 8
    | _ => s.writes
  ⟨t.pc, t.regs, s.original, w⟩

private theorem state_executeCached (s : Replay) (op : Instruction) (width : Nat) :
    (executeCached s op width).state = execute op width s.state := by
  cases op <;> simp (disch := decide) only [executeCached, state, execute, read_write]

/-- Fetch and decode the next instruction from the current byte memory. -/
def next (s : Replay) : Option Replay :=
  let h := (readLE s.state.mem s.pc 2).toNat
  if h % 4 = 3 then
    (decode32 (readLE s.state.mem s.pc 4).toNat).map (executeCached s · 4)
  else (decode16 h).map (executeCached s · 2)

/-- Projecting one replay step gives the architectural result for
every state, with the same instruction width and decode failures. -/
theorem next_eq (s : Replay) : s.next.map state = step s.state := by
  simp only [next, step, state]
  by_cases h : (readLE (read s.original s.writes) s.pc 2).toNat % 4 = 3 <;>
    simp only [h, ↓reduceIte, Option.map_map, Function.comp_def, state_executeCached] <;> rfl

end Replay

end BtcLean.Impl.ISA.RV64
