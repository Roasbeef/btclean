import BtcLean.Impl.ISA.RV64.Served
import BtcLean.Impl.ISA.RV64.Reflect.CodeNumeral
import BtcLean.Impl.ISA.RV64.Reflect.Step

/-!
  # Symbolic runs of RV64 code

  A run executes a given number of instructions. Core calls a small library
  function to reverse the bytes of a word, so a run also covers calls to it.
  Such a call counts as one instruction.

  Checked claims:
  * If the symbolic run succeeds, every machine state that fits the first
    description leads to a state that fits the last one. The run changes no
    byte outside its writable ranges.
-/

namespace BtcLean.Impl.ISA.RV64.Reflect

open BtcLean.Impl.Btcd.RiscV (Word State)
open BtcLean.Impl.ISA.Reflect

/-- The registers that a library function keeps. -/
def saved : List Nat := [2, 3, 4, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]

/-- Reverse the bytes of a word. -/
def reverse (x : BitVec 32) : BitVec 32 :=
  x.rotateRight 24 &&& 0x00ff00ff ||| x.rotateRight 8 &&& 0xff00ff00

/-- A call to this address returns the word in A0 with its bytes reversed. -/
def Reverses (p : Permissions) (lib : Library) (entry : Nat) : Prop :=
  ∀ u : State, u.pc = BitVec.ofNat 64 entry → (u.regs 1).toNat % 2 = 0 →
    u.regs 10 = ((u.regs 10).truncate 32).signExtend 64 →
    Served p lib (fun v => v.pc = u.regs 1 ∧ (∀ i ∈ saved, v.regs i = u.regs i) ∧
      v.regs 10 = (reverse ((u.regs 10).truncate 32)).signExtend 64 ∧ v.mem = u.mem) u

/-- Keep the saved registers from register `i` on. -/
def keep : Nat → List Value → List Value
  | _, [] => []
  | i, v :: rest => (match saved.any (Nat.beq i) with
    | true => v
    | false => .top) :: keep (i + 1) rest

/-- The reply of the library function. -/
def reverseCall (t : Table) (s : Snapshot) : Result Snapshot :=
  match s.reg 1, s.reg 10 with
  | .addr 0 back, .word .signed e => match (back % 2).beq 0 && Nat.blt back 0x10000000000000000 with
    | true => (t.toBits e).bind fun b =>
      .ok ⟨back, update (.word .signed (.bits (Bits.apply Nat.lor
          ((b.rotate 24).map (Nat.land 0x00ff00ff)) ((b.rotate 8).map (Nat.land 0xff00ff00)))))
        10 (keep 0 s.regs), s.cells⟩
    | false => .fail 14
  | _, _ => .fail 15

/-- One instruction or one library call. -/
def advance (t : Table) (shapes : List Shape) (c : CodeNumeral) (entry : Nat) (s : Snapshot) :
    Result Snapshot := match s.pc.beq entry with
  | true => reverseCall t s
  | false => match c.fetch s.pc with
    | some (op, width) => match (s.pc % 2).beq 0 with
      | true => step t shapes op width s
      | false => .fail 16
    | none => .fail 17

/-- A given number of instructions and library calls. -/
def run (t : Table) (shapes : List Shape) (c : CodeNumeral) (entry : Nat) :
    Nat → Snapshot → Result Snapshot
  | 0, s => .ok s
  | n + 1, s => (advance t shapes c entry s).bind (run t shapes c entry n)

variable {t : Table} {A : Assignment} {p : Permissions} {lib : Library} {shapes : List Shape}
  {c : CodeNumeral} {entry n : Nat} {s s' : Snapshot} {u : State}

private theorem nth_keep (l : List Value) (i j : Nat) :
    nth .top j (keep i l) = nth .top j l ∧ i + j ∈ saved ∨ nth .top j (keep i l) = .top := by
  induction l generalizing i j with
  | nil => exact .inr (by cases j <;> rfl)
  | cons v rest ih =>
    cases j with
    | zero =>
      unfold keep
      split
      · rename_i mem
        obtain ⟨k, mem, eq⟩ := List.any_eq_true.mp mem
        obtain rfl := Nat.eq_of_beq_eq_true eq
        exact .inl ⟨rfl, mem⟩
      · exact .inr rfl
    | succ j =>
      have := ih (i + 1) j
      rw [show i + 1 + j = i + (j + 1) by omega] at this
      exact this

private theorem reverse_holds (swap : Reverses p lib entry) (held : s.Holds t A shapes u)
    (at_ : s.pc = entry) (h : reverseCall t s = .ok s') :
    Served p lib (fun v => s'.Holds t A shapes v ∧ v.mem = u.mem) u := by
  unfold reverseCall at h
  split at h
  · rename_i back e link arg
    split at h
    · rename_i fine
      rw [Bool.and_eq_true] at fine
      obtain ⟨b, word, h⟩ := Result.of_bind h
      cases h
      have ra : u.regs 1 = BitVec.ofNat 64 back := by
        have := held.regs 1
        rw [link] at this
        exact Value.constant_holds rfl this
      have a0 : u.regs 10 = (A.den t e).signExtend 64 := by
        have := held.regs 10
        rwa [arg] at this
      have low : (u.regs 10).truncate 32 = A.den t e := by
        rw [a0]
        bv_decide
      refine (swap u (held.pc.trans (by rw [at_])) ?_ (by rw [low, a0])).mono ?_
      · rw [ra, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.blt_eq.mp fine.2)]
        exact Nat.eq_of_beq_eq_true fine.1
      · rintro v ⟨pc, kept, result, mem⟩
        refine ⟨⟨pc.trans ra, fun i => ?_, by rw [mem]; exact held.cells⟩, mem⟩
        cases i with
        | zero => exact held.regs 0
        | succ i =>
          change (nth .top (i + 1) (update _ 10 (keep 0 s.regs))).Holds t A (v.regs (i + 1))
          rcases nth_update .top (.word .signed (.bits (Bits.apply Nat.lor
            ((b.rotate 24).map (Nat.land 0x00ff00ff)) ((b.rotate 8).map
              (Nat.land 0xff00ff00))))) (i + 1) 10 (keep 0 s.regs) with ⟨eq, ne⟩ | ⟨eq, new | top⟩
          · rw [eq]
            rcases nth_keep s.regs 0 (i + 1) with ⟨eq, mem⟩ | top
            · rw [Nat.zero_add] at mem
              rw [eq, kept _ mem]
              exact held.regs (i + 1)
            · rw [top]
              trivial
          · rw [new, eq, result, low]
            change _ = _
            congr 1
            change _ = Bits.den (t.value A.free) _
            rw [Bits.den_apply .or, Bits.den_map .and, Bits.den_map .and,
              Bits.den_rotate (by decide), Bits.den_rotate (by decide), Table.toBits_den word,
              reverse, Assignment.den]
            generalize Expr.den (t.value A.free) e = y
            bv_decide
          · rw [top]
            trivial
    · contradiction
  · contradiction

private theorem advance_holds (ready : t.Ready) (layout : Layout A p shapes)
    (loaded : c.Loaded p u.mem) (swap : Reverses p lib entry) (held : s.Holds t A shapes u)
    (h : advance t shapes c entry s = .ok s') :
    Served p lib (fun v => s'.Holds t A shapes v ∧ ∀ x, ¬p.writable x → v.mem x = u.mem x) u := by
  unfold advance at h
  split at h
  · rename_i at_
    exact (reverse_holds swap held (Nat.eq_of_beq_eq_true at_) h).mono fun v done =>
      ⟨done.1, fun x _ => by rw [done.2]⟩
  · split at h
    · rename_i op width dec
      split at h
      · rename_i even
        have even := Nat.eq_of_beq_eq_true even
        obtain ⟨allowed, next⟩ := step_holds ready layout held h
        obtain ⟨fetched, low, high⟩ := CodeNumeral.fetch_holds loaded.mapped dec u.regs
        rw [← held.pc] at fetched
        have size : c.bytes.size = c.size := by simp [CodeNumeral.bytes]
        have span := loaded.executable
        rw [size] at span
        have part := span.field (s.pc - c.base) width (by omega)
        rw [← BitVec.ofNat_add, show c.base + (s.pc - c.base) = s.pc by omega, ← held.pc] at part
        have align : u.pc.toNat % 2 = 0 := by
          rw [held.pc, BitVec.toNat_ofNat]
          omega
        have one : CheckedStep p u (Btcd.RiscV.execute op width u) :=
          ⟨align, op, width, fetched, part, allowed, rfl⟩
        exact .code (.single one) (.done ⟨next, fun x out =>
          CheckedTrace.frame (.single one) out⟩)
      · contradiction
    · contradiction

/-- A successful symbolic run describes the machine run. -/
theorem run_holds (ready : t.Ready) (layout : Layout A p shapes) (loaded : c.Loaded p u.mem)
    (swap : Reverses p lib entry) (held : s.Holds t A shapes u)
    (h : run t shapes c entry n s = .ok s') :
    Served p lib (fun v => s'.Holds t A shapes v ∧ ∀ x, ¬p.writable x → v.mem x = u.mem x) u := by
  induction n generalizing s u with
  | zero =>
    cases h
    exact .done ⟨held, fun _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨r, first, rest⟩ := Result.of_bind h
    refine (advance_holds ready layout loaded swap held first).bind fun v ⟨next, same⟩ => ?_
    have loaded' : c.Loaded p v.mem := ⟨fun i lt => by
      rw [same _ (p.protectedCode _ (loaded.executable.2 i lt))]
      exact loaded.mapped i lt, loaded.executable⟩
    exact (ih loaded' next rest).mono fun w ⟨last, same'⟩ =>
      ⟨last, fun x out => (same' x out).trans (same x out)⟩

end BtcLean.Impl.ISA.RV64.Reflect
