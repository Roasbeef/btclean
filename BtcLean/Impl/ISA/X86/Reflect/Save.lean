import BtcLean.Impl.ISA.X86.Reflect.Look

/-!
  # Writing an operand in a symbolic run on x86-64

  Checked claims:
  * A successful write is permitted, and the new description fits the new
    registers and the new memory.
-/

namespace BtcLean.Impl.ISA.X86.Reflect

open BtcLean.Impl.Btcd.RiscV (Word readLE storeLE)
open BtcLean.Impl.ISA.Reflect
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open Wide (reads writes user location)

/-- Write the low `n` bits of a register value to an address. -/
def poke (t : Table) (shapes : List Shape) (s : Snapshot) (n : Nat) (v : Value) (c : Cell) :
    Result Snapshot :=
  (find shapes v (n / 8) true).bind fun q => match n with
    | 64 => .ok (s.set q c)
    | 32 => c.load.expr.bind fun e =>
        .ok (s.set q ((s.cells.get q).setHalf (Nat.ble 4 (q.offset % 8)) (.some e)))
    | 8 => c.load.expr.bind fun e => ((s.half q).store t (q.offset % 8 % 4) e).bind fun h =>
        .ok (s.set q ((s.cells.get q).setHalf (Nat.ble 4 (q.offset % 8)) h))
    | _ => .fail 30

/-- Write the low `n` bits of a register value to an operand. -/
def save (t : Table) (shapes : List Shape) (s : Snapshot) (n : Nat) (d : Operand) (c : Cell) :
    Result Snapshot := match d with
  | .reg i => match n with
    | 64 => .ok (s.put i c)
    | 32 => .ok (s.put i (.whole (cut c.load)))
    | _ => .fail 31
  | .imm _ => .fail 32
  | a => (s.target t a).bind fun v => poke t shapes s n v c

variable {t : Table} {A : Assignment} {p : Permissions} {shapes : List Shape} {s s' : Snapshot}
  {u : State} {q : Place} {v : Value} {c : Cell} {x y : Word} {d : Operand} {n : Nat}

private theorem store_holds {base off : Nat} {r : Shape} {new : Cell}
    (layout : Layout A (user p) shapes) (held : s.Holds t A shapes u) (pos : 0 < n)
    (small : n ∣ 8) (valid : Place.Inside shapes base off n true q r) (part : q.offset % n = 0)
    (cell : ∀ m b, q.offset % 8 % n = 0 → (s.cells.get q).Holds t A (readLE m b 8) →
      new.Holds t A (readLE (storeLE n m (b + BitVec.ofNat 64 (q.offset % 8)) y) b 8)) :
    (s.set q new).Holds t A shapes
      { u with mem := storeLE n u.mem (r.start A + BitVec.ofNat 64 q.offset) y } := by
  obtain ⟨k, hk⟩ := small
  have bound : q.offset % 8 % n = 0 := by
    rw [hk, Nat.mod_mul_right_mod]
    exact part
  refine Snapshot.set_holds held (Cells.set_holds layout held.cells y valid pos ?_
    (cell _ _ bound (Cells.get_holds held.cells pos valid)))
  have lt : q.offset % 8 < 8 := Nat.mod_lt _ (by decide)
  obtain ⟨j, hj⟩ := Nat.dvd_of_mod_eq_zero bound
  rw [hj] at lt ⊢
  have : j < k := by
    rw [hk] at lt
    exact Nat.lt_of_mul_lt_mul_left lt
  calc n * j + n = n * (j + 1) := by rw [Nat.mul_succ]
    _ ≤ n * k := Nat.mul_le_mul_left _ this
    _ = 8 := hk.symm

/-- The new description fits the new memory, and the program may use the bytes. -/
theorem poke_holds (layout : Layout A (user p) shapes) (held : s.Holds t A shapes u)
    (fits : v.Holds t A x) (new : c.Holds t A y) (h : poke t shapes s n v c = .ok s') :
    s'.Holds t A shapes
        { u with mem := storeLE (n / 8) u.mem x ((y.setWidth n).setWidth 64) } ∧
      Span (reads p) x (n / 8) ∧ Span (writes p) x (n / 8) := by
  obtain ⟨q, place, h⟩ := Result.of_bind h
  obtain ⟨_, _, r, valid, at_, part, may, can⟩ := find_holds layout fits place
  refine ⟨?_, may, can rfl⟩
  subst at_
  split at h
  · cases h
    refine store_holds layout held (by decide) (by decide) valid part fun m b part _ => ?_
    rw [Nat.mod_mod] at part
    rw [part, BitVec.add_zero, Btcd.RiscV.readLE_store64]
    simpa using new
  · obtain ⟨e, word, h⟩ := Result.of_bind h
    cases h
    refine store_holds layout held (by decide) (by decide) valid part fun m b part old => ?_
    have words := Cell.store_half m b ((y.setWidth 32).setWidth 64)
      (Nat.mod_lt q.offset (by decide)) part
    refine Cell.setHalf_holds old ?_ words.2
    rw [words.1]
    have low := Value.expr_low word (Cell.load_holds new)
    rw [Half.Holds, ← low]
    bv_decide
  · obtain ⟨e, word, h⟩ := Result.of_bind h
    obtain ⟨k, stored, h⟩ := Result.of_bind h
    cases h
    refine store_holds layout held (by decide) (by decide) valid part fun m b _ old => ?_
    have bytes := Cell.store_byte m b ((y.setWidth 8).setWidth 64)
      (Nat.mod_lt q.offset (by decide))
    refine Cell.setHalf_holds old ?_ bytes.2
    have low := Value.expr_low word (Cell.load_holds new)
    have same : ((y.setWidth 8).setWidth 64).truncate 32 &&& 0xff#32 =
        A.den t e &&& 0xff#32 := by
      rw [← low]
      bv_decide
    rw [bytes.1, same]
    exact Half.store_holds (Nat.mod_lt _ (by decide)) (Cell.half_holds old _) stored
  · contradiction

/-- The new description fits the new state, and the program may use the operand. -/
theorem save_holds (ready : t.Ready) (layout : Layout A (user p) shapes)
    (held : s.Holds t A shapes u) (new : c.Holds t A y)
    (h : save t shapes s n d c = .ok s') :
    s'.Holds t A shapes (Wide.write u n d (y.setWidth n)) ∧
      Wide.Reaches (reads p) u (n / 8) d ∧ Wide.Reaches (writes p) u (n / 8) d := by
  unfold save at h
  split at h
  · rename_i i
    refine ⟨?_, trivial, trivial⟩
    split at h
    · cases h
      have := Snapshot.put_holds held new i
      simpa [Wide.write, Wide.putReg, Wide.blend] using this
    · cases h
      have := Snapshot.put_holds held (c := .whole _) (cut_holds (Cell.load_holds new)) i
      simpa [Wide.write, Wide.putReg, Wide.blend] using this
    · contradiction
  · contradiction
  · obtain ⟨v, one, h⟩ := Result.of_bind h
    have all := poke_holds layout held (target_holds ready held one) new h
    cases d with
    | reg i => contradiction
    | imm v => contradiction
    | rip d => exact all
    | mem f b i k d => exact all

/-- The same for a value. -/
theorem keep_holds (ready : t.Ready) (layout : Layout A (user p) shapes)
    (held : s.Holds t A shapes u) (new : v.Holds t A y)
    (h : save t shapes s n d (.whole v) = .ok s') :
    s'.Holds t A shapes (Wide.write u n d (y.setWidth n)) ∧
      Wide.Reaches (reads p) u (n / 8) d ∧ Wide.Reaches (writes p) u (n / 8) d :=
  save_holds (c := .whole v) ready layout held new h

end BtcLean.Impl.ISA.X86.Reflect
