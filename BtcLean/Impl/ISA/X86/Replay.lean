import BtcLean.Impl.ISA.X86.Machine
import Std.Data.HashMap.Lemmas

/-!
  # Concrete x86-64 replay with a finite map of writes

  Long traces repeatedly store to the same stack addresses. Looking
  through every preceding store for each instruction byte makes the
  replay quadratic. Keep only the latest byte at each address. The
  ordinary executor still computes every value, including both halves
  of a vector store. Fetch sees every earlier write.

  Checked claims:
  * An empty write map denotes the supplied architectural state.
  * Every replay step projects to the architectural step, including
    decode failure, unknown flags, alignment checks and address wrap.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word Memory storeLE)

/-- A replay keeps the instruction pointer, registers, flags and FS
base with an initial memory and the last write to each address. -/
structure Replay where
  /-- The current instruction pointer. -/
  pc : Word
  /-- The current integer and vector register file. -/
  regs : Nat → Word
  /-- The flags available to subsequent instructions. -/
  flags : Flags
  /-- The original code and data memory. -/
  original : Memory
  /-- The last byte written to each modified address. -/
  writes : Std.HashMap Word (BitVec 8)
  /-- The segment base for FS-relative operands. -/
  fsBase : Word

namespace Replay

set_option maxRecDepth 4096

private abbrev Writes := Std.HashMap Word (BitVec 8)

private def read (m : Memory) (w : Writes) (a : Word) : BitVec 8 :=
  match w[a]? with
  | some b => b
  | none => m a

-- Read back the bytes from the actual post-state so the cache
-- never needs its own implementation of arithmetic or flag effects.
private def collect (m : Memory) (w : Writes) (a : Word) : Nat → Writes
  | 0 => w
  | n + 1 =>
    let x := a + BitVec.ofNat 64 n
    (collect m w a n).insert x (m x)

private theorem read_collect (m t : Memory) (w : Writes) (a x : Word) (n : Nat) :
    read m (collect t w a n) x = if (x - a).toNat < n then t x else read m w x := by
  induction n with
  | zero => simp [collect]
  | succ n ih =>
    by_cases last : a + BitVec.ofNat 64 n = x
    · have lt : (x - a).toNat < n + 1 := by
        rw [← last, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
        exact Nat.lt_succ_of_le (Nat.mod_le _ _)
      rw [ite_eq_left lt]
      simp [read, collect, last]
    have ne : (x - a).toNat ≠ n := by
      intro h
      apply last
      rw [← h, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
    have same : read m (collect t w a (n + 1)) x = read m (collect t w a n) x := by
      simp only [read, collect, Std.HashMap.getElem?_insert, beq_iff_eq, ite_eq_right last]
    rw [same, ih]
    split <;> split <;> first | rfl | omega

private def dest (s : State) (size : Nat) : Operand → Word × Nat
  | .rip v => (s.pc + v, size)
  | .mem f b i k v => (addressOf s f b i k v, size)
  | _ => (0, 0)

private def region (s : State) (n : Nat) (op : Instruction) : Word × Nat :=
  let fall := { s with pc := s.pc + BitVec.ofNat 64 n }
  match op with
  | .mov w d _ | .add w d _ | .sub w d _ | .xor w d _ | .band w d _
  | .neg w d | .dec w d | .inc w d => dest fall (if w then 8 else 4) d
  | .shl d _ | .sar d _ | .shr d _ => dest fall 8 d
  | .storeByte d _ | .storeImmByte d _ | .setcc _ d | .lockByte _ d _ | .addImmByte d _ =>
    dest fall 1 d
  | .borStore w d _ => dest fall (if w then 8 else 4) d
  | .storeWord d _ | .storeImmWord d _ => dest fall 2 d
  | .repStosq | .repMovsq => (s.regs 7, 8 * (s.regs 1).toNat)
  | .repStosd => (s.regs 7, 4 * (s.regs 1).toNat)
  | .movqStore d _ | .movhps d _ => dest fall 8 d
  | .movups d _ | .movaps d _ => dest fall 16 d
  | .movqStack _ d => (s.regs 4 + d, 8)
  | .push _ | .pushImm _ | .pushFrame _ | .pushRbx _
  | .call _ | .callTable | .callSlot _ | .callRcx | .callReg _ =>
    (s.regs 4 - 8, 8)
  | _ => (0, 0)

private theorem store_out {x a : Word} {n : Nat} (m : Memory) (v : Word)
    (out : n ≤ (x - a).toNat) : storeLE n m a v x = m x := by
  simp only [storeLE, ite_eq_right (Nat.not_lt.mpr out)]

private theorem pair_out {x a : Word} (m : Memory) (lo hi : Word)
    (out : 16 ≤ (x - a).toNat) :
    storeLE 8 (storeLE 8 m a lo) (a + 8) hi x = m x := by
  have upper : 8 ≤ (x - (a + 8)).toNat := by
    rw [← BitVec.sub_sub, BitVec.toNat_sub]
    change 8 ≤ (2 ^ 64 - 8 + (x - a).toNat) % 2 ^ 64
    omega
  exact (store_out _ _ upper).trans (store_out _ _ (by omega))

variable {s t : State} {x : Word}

private theorem write_out {w : Bool} {d : Operand} {v : Word}
    (eq : write s w d v = some t) {f : Flags}
    (out : let r := dest { s with flags := f } (if w then 8 else 4) d
           r.2 ≤ (x - r.1).toNat) : t.mem x = s.mem x := by
  cases d <;> simp only [write, dest, Option.some.injEq] at eq out
  all_goals first | contradiction | subst t
  all_goals first | rfl | exact store_out _ _ out

private theorem execute_out {op : Instruction} {n : Nat}
    (done : execute op n s = some t)
    (out : (region s n op).2 ≤ (x - (region s n op).1).toNat) :
    t.mem x = s.mem x := by
  cases op <;> dsimp only [region] at out
  case mov | add | sub | xor | band | neg | dec | inc | shl | shr | sar =>
    simp only [execute] at done
    have keep := write_out (x := x) (f := s.flags) done out
    exact keep
  case setcc cc d =>
    cases bit : s.flags.test cc <;> cases d <;>
      simp only [execute, bit, Option.some.injEq] at done
    all_goals first | contradiction | subst t
    all_goals first | rfl | exact store_out _ _ out
  case storeWord d _ | storeByte d _ | storeImmByte d _ | storeImmWord d _ | movqStore d _
      | movhps d _ | lockByte _ d _ | addImmByte d _ | borStore _ d _ =>
    cases d <;> simp only [execute, Option.some.injEq] at done
    all_goals first | contradiction | subst t
    exact store_out _ _ out
  case movups d _ | movaps d _ =>
    cases d <;> simp only [execute, Option.some.injEq] at done
    all_goals first | contradiction | subst t | (split at done <;> cases done)
    exact pair_out _ _ _ out
  case repStosq | repMovsq | repStosd =>
    simp only [execute] at done
    split at done
    · cases done
      exact ite_eq_right (Nat.not_lt.mpr out)
    contradiction
  case push | pushImm | pushFrame | pushRbx | call | callTable | callSlot | callRcx | callReg |
      movqStack =>
    simp only [execute, Option.some.injEq] at done
    subst t
    exact store_out _ _ out
  case jmpMem a | cmpWord a _ | movdqu _ a | movzx _ _ a | lea _ _ a | testMask a _ =>
    cases a <;> simp only [execute, write, Option.some.injEq] at done <;>
      first | contradiction | subst t; rfl
  all_goals
    simp only [execute, write, bind, Option.bind, pure] at done
    repeat' (split at done <;> simp only [Option.some.injEq, reduceCtorEq] at done)
    all_goals first | contradiction | cases done; rfl

/-- Start replay at any x86-64 instruction boundary. -/
def start (s : State) : Replay := ⟨s.pc, s.regs, s.flags, s.mem, ∅, s.fsBase⟩

/-- Project a replay to the architectural state and its full byte memory. -/
def state (s : Replay) : State :=
  ⟨s.pc, s.regs, s.flags, read s.original s.writes, s.fsBase⟩

/-- Starting replay preserves the entire input state. -/
theorem state_start (s : State) : (start s).state = s := by
  have empty : read s.mem ∅ = s.mem := by
    funext p
    simp [read]
  simp [start, state, empty]

private def save (s : Replay) (op : Instruction) (n : Nat) (t : State) : Replay :=
  let (a, k) := region s.state n op
  ⟨t.pc, t.regs, t.flags, s.original, collect t.mem s.writes a k, t.fsBase⟩

private theorem state_save {s : Replay} {op : Instruction} {n : Nat}
    (done : execute op n s.state = some t) : (save s op n t).state = t := by
  have mem : (save s op n t).state.mem = t.mem := by
    funext p
    simp only [save, state, read_collect]
    split
    · rfl
    · rename_i outside
      exact (execute_out done (Nat.le_of_not_lt outside)).symm
  exact congrArg (fun m => State.mk t.pc t.regs t.flags m t.fsBase) mem

/-- Fetch and execute the next instruction from the current memory. -/
def next (s : Replay) : Option Replay := do
  let (op, n) ← firstDecode (parcels s.state.mem s.pc) 15
  let t ← execute op n s.state
  return save s op n t

/-- Each replay step has exactly the same result as an architectural
step, including failure to decode or execute the instruction. -/
theorem next_eq (s : Replay) : s.next.map state = step s.state := by
  unfold next step
  change _ = (firstDecode (parcels s.state.mem s.pc) 15).bind (fun (op, n) =>
    execute op n s.state)
  cases firstDecode (parcels s.state.mem s.pc) 15 with
  | none => rfl
  | some pair =>
    obtain ⟨op, n⟩ := pair
    simp only [bind, Option.bind, pure]
    cases h : execute op n s.state with
    | none => rfl
    | some t => exact congrArg some (state_save h)

end Replay

end BtcLean.Impl.ISA.X86
