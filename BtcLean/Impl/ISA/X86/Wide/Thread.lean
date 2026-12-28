import BtcLean.Impl.ISA.X86.ServedSegment
import BtcLean.Impl.ISA.X86.Wide.Stretch

/-!
  # The thread base on the wide x86-64 machine

  No instruction of the model writes the FS base. So a run keeps it if the
  library does.

  Checked claims:
  * Every instruction and every run keep the thread base.
  * Every conclusion of a run also holds together with the first thread base.
-/

namespace BtcLean.Impl.ISA.X86.Wide

open BtcLean.Impl.Btcd.RiscV (Word)
open BtcLean.Impl.ISA.RV64 (Permissions)

variable {p : Permissions} {lib : Library} {post : State → Prop} {s t : State}

private theorem write_base (s : State) (n : Nat) (d : Operand) (v : BitVec n) :
    (write s n d v).fsBase = s.fsBase := by
  cases d <;> rfl

private theorem finish_base (s : State) (n : Nat) (d : Operand) (v : BitVec n) (f : Flags) :
    (finish s n d v f).fsBase = s.fsBase := write_base ..

private theorem alu_base {n : Nat} {d : Operand} {x y : BitVec n} {op : Alu}
    (h : alu s n d x y op = some t) : t.fsBase = s.fsBase := by
  cases op <;> simp only [alu, Option.some.injEq, Option.map_eq_some_iff] at h
  case adc | sbb =>
    obtain ⟨c, -, rfl⟩ := h
    exact finish_base ..
  case cmp => exact h ▸ rfl
  all_goals exact h ▸ finish_base ..

private theorem turn_base {n k : Nat} {d : Operand} {x : BitVec n} {op : Turn}
    (h : turn s n d x k op = some t) : t.fsBase = s.fsBase := by
  cases op <;> simp only [turn, Option.some.injEq, Option.map_eq_some_iff] at h
  case rcl | rcr =>
    obtain ⟨c, -, rfl⟩ := h
    exact finish_base ..
  all_goals exact h ▸ finish_base ..

private theorem scan_base {n d k : Nat} {x : BitVec n} (h : scan s n d x k = some t) :
    t.fsBase = s.fsBase := by
  unfold scan at h
  split_ifs at h <;> cases h
  · rfl
  · exact finish_base ..

private theorem pair_base (s : State) (n : Nat) (x y : BitVec n) (f : Flags) :
    (writePair s n x y f).fsBase = s.fsBase := (finish_base ..).trans (write_base ..)

/-- No instruction changes the thread base. -/
theorem execute_base {op : Instruction} {len : Nat} (h : execute op len s = some t) :
    t.fsBase = s.fsBase := by
  unfold execute at h
  cases op <;> simp only [filled, copied, Option.map_eq_some_iff, Option.some.injEq] at h
  case alu => exact (alu_base h :)
  case turn => exact (turn_base h :)
  case bsf | bsr => exact (scan_base h :)
  case nop | test | bt | push | pop | leave | jmp | jump | call | invoke | ret | merge | half
      | lanes | shiftLanes | shiftBytes | shuffle | shufpd | toReal | load | compareReal =>
    cases h
    rfl
  case not | mov | extend | lea | signs | bswap | storeHalf | store | ofReal =>
    cases h
    exact write_base ..
  case neg | inc | dec | imul | bts | btr | btc | double =>
    cases h
    exact finish_base ..
  case setcc | cmov =>
    obtain ⟨c, -, rfl⟩ := h
    exact write_base ..
  case jcc | real =>
    obtain ⟨c, -, rfl⟩ := h
    rfl
  case mul =>
    cases h
    exact pair_base ..
  case div =>
    obtain ⟨c, -, rfl⟩ := h
    exact pair_base ..
  case tzcnt =>
    split_ifs at h
    cases h
    exact finish_base ..
  case xchg =>
    cases h
    exact (write_base ..).trans (write_base ..)
  case xadd =>
    split_ifs at h <;> exact h ▸ (finish_base ..).trans (write_base ..)
  case cmpxchg =>
    split_ifs at h <;> exact h ▸ write_base ..
  case repStosq | repStosd =>
    split_ifs at h
    cases h
    rfl
  case repMovsq =>
    split_ifs at h
    cases h
    rfl
  case move d a =>
    cases d <;> cases h <;> rfl

/-- A step keeps the thread base. -/
theorem Step.base (h : Step p s t) : t.fsBase = s.fsBase := by
  rcases h with ⟨_, _, _, _, _, _, run, _⟩ | ⟨_, _, _, _, _, _, _, run, _⟩
  · exact execute_fsBase run
  · exact execute_base run

/-- A run keeps the thread base. -/
theorem Trace.base (h : Trace p s t) : t.fsBase = s.fsBase := by
  induction h with
  | refl => rfl
  | tail _ step ih => exact step.base.trans ih

/-- Every conclusion of a run also holds together with the first thread base. -/
theorem Leads.based (h : Leads p lib s post) (steady : Steady lib) :
    Leads p lib s fun t => post t ∧ t.fsBase = s.fsBase :=
  h (fun s => Leads p lib s fun t => post t ∧ t.fsBase = s.fsBase)
    (fun _ done => .done ⟨done, rfl⟩)
    (fun _ _ path rest => Served.code path (rest.mono fun _ k =>
      ⟨k.1, k.2.trans (Trace.base path)⟩))
    fun s ready some rest => .call ready some fun t reply =>
      (rest t reply).mono fun _ k => ⟨k.1, k.2.trans (steady s t ready reply)⟩

end BtcLean.Impl.ISA.X86.Wide
