import BtcLean.Impl.ISA.Reflect.Value

/-!
  # Symbolic contents of 4 bytes of memory

  A compiler stores a word as a whole or byte by byte. While the bytes
  arrive one at a time, a mask tells which bits are known.

  Checked claims:
  * Storing one byte and loading one byte describe the machine operation.
-/

namespace BtcLean.Impl.ISA.Reflect

/-- The contents of 4 bytes, least significant byte first. -/
inductive Half where
  /-- Nothing is known. -/
  | none
  /-- The whole word is known. -/
  | some (e : Expr)
  /-- The bits of the mask agree with the given word. -/
  | part (mask : Nat) (b : Bits)
  deriving Repr, Inhabited, Lean.ToExpr

namespace Half

/-- The concrete word fits the description. -/
def Holds (t : Table) (A : Assignment) (x : BitVec 32) : Half → Prop
  | none => True
  | some e => x = A.den t e
  | part m b => x &&& BitVec.ofNat 32 m = b.den (t.value A.free) &&& BitVec.ofNat 32 m

/-- The mask of the known bits. -/
def mask : Half → Nat
  | none => 0
  | some _ => Bits.ones
  | part m _ => m

/-- A word that agrees with the contents on the known bits. -/
def bits (t : Table) : Half → Result Bits
  | none => .ok (.leaf 0)
  | some e => t.toBits e
  | part _ b => .ok b

variable {t : Table} {A : Assignment} {h h' : Half} {x : BitVec 32} {b : Bits} {e : Expr}

private theorem ones_word : BitVec.ofNat 32 Bits.ones = BitVec.allOnes 32 := by decide

/-- Every description is a word with a mask. -/
theorem bits_holds (fits : h.Holds t A x) (eq : h.bits t = .ok b) :
    x &&& BitVec.ofNat 32 h.mask = b.den (t.value A.free) &&& BitVec.ofNat 32 h.mask := by
  cases h with
  | none => simp [mask]
  | some e => rw [fits, mask, Table.toBits_den eq, Assignment.den]
  | part m b =>
    cases eq
    exact fits

/-- The second description follows from the first. -/
def fits : Half → Half → Bool
  | _, none => true
  | some x, some y => x.beq y
  | part m b, part n c => m.beq n && b.beq c
  | _, _ => false

/-- A weaker description fits the same contents. -/
theorem fits_holds (eq : fits h h' = true) (held : h.Holds t A x) : h'.Holds t A x := by
  unfold fits at eq
  split at eq
  · trivial
  · rwa [← Expr.eq_of_beq eq]
  · rw [Bool.and_eq_true] at eq
    rwa [← Nat.eq_of_beq_eq_true eq.1, ← Bits.eq_of_beq eq.2]
  · contradiction

/-- The word as a register value. -/
def load (m : Mode) : Half → Value
  | some e => .word m e
  | _ => .top

/-- Loading a word with either extension. -/
theorem load_holds {m : Mode} {w : BitVec 64} (fits : h.Holds t A x) (eq : m.Holds x w) :
    (h.load m).Holds t A w := by
  cases h with
  | some e =>
    rw [Holds] at fits
    rwa [load, Value.Holds, ← fits]
  | _ => trivial

/-- One byte as a register value. -/
def loadByte (t : Table) (m : Mode) (k : Nat) : Half → Result Value
  | some e => (t.turn (8 * k) 0xff e).bind fun e => .ok (.word m e)
  | _ => .ok .top

/-- Loading one byte. -/
theorem loadByte_holds {m : Mode} {k : Nat} {v : Value} {w : BitVec 64} (fits : h.Holds t A x)
    (eq : h.loadByte t m k = .ok v) (byte : m.Holds (x >>> (8 * k) &&& 0xff) w) :
    v.Holds t A w := by
  cases h with
  | some e =>
    obtain ⟨e', turn, done⟩ := Result.of_bind eq
    cases done
    obtain ⟨lt, den⟩ := Table.turn_den (free := A.free) turn
    rw [Holds] at fits
    rw [fits] at byte
    rw [Value.Holds, Assignment.den, den]
    convert byte using 1
    rw [Assignment.den]
    generalize Expr.den (t.value A.free) e = y
    have : k < 4 := by omega
    interval_cases k <;>
      simp only [mul_zero, mul_one, Nat.reduceMul, BitVec.ushiftRight_zero,
        BitVec.ofNat_eq_ofNat] <;> bv_decide
  | _ =>
    cases eq
    trivial

/-- Replace one byte. -/
def store (t : Table) (h : Half) (k : Nat) (e : Expr) : Result Half :=
  (h.bits t).bind fun old => (t.toBits e).bind fun new =>
    let byte := 0xff <<< (8 * k)
    let both := Bits.apply Nat.lor (old.map (Nat.land (Nat.xor Bits.ones byte)))
      ((new.rotate ((32 - 8 * k) % 32)).map (Nat.land byte))
    let known := h.mask ||| byte
    match known.beq Bits.ones with
    | true => .ok (.some (.bits both))
    | false => .ok (.part known both)

/-- Storing one byte. -/
theorem store_holds {k : Nat} (lt : k < 4) (fits : h.Holds t A x)
    (eq : h.store t k e = .ok h') : h'.Holds t A
      (x &&& ~~~(0xff#32 <<< (8 * k)) ||| (A.den t e &&& 0xff#32) <<< (8 * k)) := by
  obtain ⟨old, hold, eq⟩ := Result.of_bind eq
  obtain ⟨new, hnew, eq⟩ := Result.of_bind eq
  dsimp only at eq
  have before := bits_holds fits hold
  have den : (Bits.apply Nat.lor (old.map (Nat.land (Nat.xor Bits.ones (0xff <<< (8 * k)))))
      ((new.rotate ((32 - 8 * k) % 32)).map (Nat.land (0xff <<< (8 * k))))).den
        (t.value A.free) = old.den (t.value A.free) &&& ~~~(0xff#32 <<< (8 * k)) |||
          (A.den t e &&& 0xff#32) <<< (8 * k) := by
    rw [Bits.den_apply .or, Bits.den_map .and, Bits.den_map .and,
      Bits.den_rotate (Nat.mod_lt _ (by decide)), Table.toBits_den hnew, Assignment.den]
    generalize Bits.den (t.value A.free) old = y
    generalize Expr.den (t.value A.free) e = z
    interval_cases k <;>
      simp only [Bits.ones, mul_zero, mul_one, Nat.reduceMul, Nat.shiftLeft_zero,
        Nat.reduceShiftLeft, Nat.xor_eq, BitVec.ofNat_xor, tsub_zero, Nat.reduceSub, Nat.mod_self,
        Nat.reduceMod, BitVec.shiftLeft_zero, BitVec.reduceHShiftLeft, BitVec.reduceNot] <;>
      bv_decide
  have known : BitVec.ofNat 32 (h.mask ||| 0xff <<< (8 * k)) =
      BitVec.ofNat 32 h.mask ||| 0xff#32 <<< (8 * k) := by
    rw [show BitVec.ofNat 32 (h.mask ||| 0xff <<< (8 * k)) =
      BitVec.ofNat 32 h.mask ||| BitVec.ofNat 32 (0xff <<< (8 * k)) from Bitwise.or.hom _ _]
    interval_cases k <;> rfl
  have after : (x &&& ~~~(0xff#32 <<< (8 * k)) ||| (A.den t e &&& 0xff#32) <<< (8 * k)) &&&
      BitVec.ofNat 32 (h.mask ||| 0xff <<< (8 * k)) =
      (old.den (t.value A.free) &&& ~~~(0xff#32 <<< (8 * k)) |||
        (A.den t e &&& 0xff#32) <<< (8 * k)) &&&
      BitVec.ofNat 32 (h.mask ||| 0xff <<< (8 * k)) := by
    rw [known]
    generalize BitVec.ofNat 32 h.mask = m at before ⊢
    generalize Bits.den (t.value A.free) old = y at before ⊢
    generalize A.den t e = z
    interval_cases k <;>
      simp only [mul_zero, mul_one, Nat.reduceMul, BitVec.shiftLeft_zero,
        BitVec.reduceHShiftLeft, BitVec.reduceNot] <;> bv_decide
  split at eq
  · rename_i whole
    cases eq
    change _ = Bits.den (t.value A.free) _
    rw [den]
    rw [Nat.eq_of_beq_eq_true whole, ones_word, BitVec.and_allOnes, BitVec.and_allOnes] at after
    exact after
  · cases eq
    rw [Holds, den]
    exact after

end Half

end BtcLean.Impl.ISA.Reflect
