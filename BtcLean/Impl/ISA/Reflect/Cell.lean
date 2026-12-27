import BtcLean.Impl.ISA.Reflect.Half
import BtcLean.Impl.Btcd.RiscV.Machine

/-!
  # Symbolic contents of 8 bytes of memory

  A slot of a stack frame holds a whole register, or two words of 4 bytes.

  Checked claims:
  * A load from a slot or a store to it at offset `k` acts on the bytes as
    the symbolic operation describes.
-/

namespace BtcLean.Impl.ISA.Reflect

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)

/-- The contents of 8 bytes, least significant byte first. -/
inductive Cell where
  /-- A whole register. -/
  | whole (v : Value)
  /-- Two words. -/
  | pair (low high : Half)
  deriving Repr, Lean.ToExpr

namespace Cell

/-- The upper or the lower word of a register. -/
def pick (high : Bool) (w : Word) : BitVec 32 := match high with
  | true => (w >>> 32).truncate 32
  | false => w.truncate 32

/-- The concrete bytes fit the description. -/
def Holds (t : Table) (A : Assignment) (w : Word) : Cell → Prop
  | whole v => v.Holds t A w
  | pair low high => low.Holds t A (pick false w) ∧ high.Holds t A (pick true w)

/-- One of the two words. -/
def half (high : Bool) : Cell → Half
  | pair l h => match high with
    | true => h
    | false => l
  | whole (.word _ e) => match high with
    | true => .none
    | false => .some e
  | whole _ => .none

/-- Replace one of the two words. -/
def setHalf (c : Cell) (high : Bool) (h : Half) : Cell := match high with
  | true => pair (c.half false) h
  | false => pair h (c.half true)

/-- The cell as a register value. -/
def load : Cell → Value
  | whole v => v
  | pair (.some e) _ => .word .loose e
  | pair _ _ => .top

/-- The second description follows from the first. -/
def fits (c : Cell) : Cell → Bool
  | whole v => c.load.fits v
  | pair l h => (c.half false).fits l && (c.half true).fits h

variable {t : Table} {A : Assignment} {c d : Cell} {h : Half} {w w' : Word}

/-- One word of a cell. -/
theorem half_holds (fits : c.Holds t A w) (high : Bool) :
    (c.half high).Holds t A (pick high w) := by
  unfold half
  split
  · cases high
    · exact fits.1
    · exact fits.2
  · cases high
    · exact Mode.Holds.low fits
    · trivial
  · trivial

/-- A change of one word that keeps the other one. -/
theorem setHalf_holds {high : Bool} (fits : c.Holds t A w) (new : h.Holds t A (pick high w'))
    (other : pick (!high) w' = pick (!high) w) : (c.setHalf high h).Holds t A w' := by
  cases high
  · exact ⟨new, other ▸ half_holds fits true⟩
  · exact ⟨other ▸ half_holds fits false, new⟩

/-- Loading 8 bytes. -/
theorem load_holds (fits : c.Holds t A w) : c.load.Holds t A w := by
  unfold load
  split
  · exact fits
  · exact fits.1
  · trivial

/-- A weaker description fits the same contents. -/
theorem fits_holds (eq : c.fits d = true) (held : c.Holds t A w) : d.Holds t A w := by
  cases d with
  | whole v => exact Value.fits_holds eq (load_holds held)
  | pair l h =>
    rw [fits, Bool.and_eq_true] at eq
    exact ⟨Half.fits_holds eq.1 (half_holds held false),
      Half.fits_holds eq.2 (half_holds held true)⟩

/-- The bytes of a cell. -/
private theorem bytes (m : Memory) (a : Word) : readLE m a 8 =
    m (a + 7) ++ m (a + 6) ++ m (a + 5) ++ m (a + 4) ++ m (a + 3) ++ m (a + 2) ++ m (a + 1) ++
      m a := by
  simp only [readLE]
  simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero]
  bv_decide

private theorem gap (a : Word) (i k : Nat) :
    a + BitVec.ofNat 64 i - (a + BitVec.ofNat 64 k) = BitVec.ofNat 64 i - BitVec.ofNat 64 k := by
  generalize BitVec.ofNat 64 i = x
  generalize BitVec.ofNat 64 k = y
  bv_decide

private theorem side : Nat.ble 4 0 = false ∧ Nat.ble 4 1 = false ∧ Nat.ble 4 2 = false ∧
    Nat.ble 4 3 = false ∧ Nat.ble 4 4 = true ∧ Nat.ble 4 5 = true ∧ Nat.ble 4 6 = true ∧
    Nat.ble 4 7 = true := by decide

/-- A load of 4 bytes. -/
theorem read_half (m : Memory) (a : Word) {k : Nat} (lt : k < 8) (align : k % 4 = 0) :
    readLE m (a + BitVec.ofNat 64 k) 4 = (pick (Nat.ble 4 k) (readLE m a 8)).setWidth 64 := by
  have cases : k = 0 ∨ k = 4 := by omega
  rcases cases with rfl | rfl <;>
    simp only [readLE, pick, BitVec.add_zero, BitVec.add_assoc, BitVec.reduceAdd,
      BitVec.ofNat_eq_ofNat] <;> bv_decide

/-- A load of one byte. -/
theorem read_byte (m : Memory) (a : Word) {k : Nat} (lt : k < 8) :
    readLE m (a + BitVec.ofNat 64 k) 1 =
      (pick (Nat.ble 4 k) (readLE m a 8) >>> (8 * (k % 4)) &&& 0xff).setWidth 64 := by
  interval_cases k <;>
    simp only [readLE, pick, BitVec.add_zero, BitVec.ofNat_eq_ofNat, Nat.reduceMod,
      Nat.reduceMul] <;> bv_decide

/-- A store of 4 bytes. -/
theorem store_half (m : Memory) (a v : Word) {k : Nat} (lt : k < 8) (align : k % 4 = 0) :
    pick (Nat.ble 4 k) (readLE (storeLE 4 m (a + BitVec.ofNat 64 k) v) a 8) = v.truncate 32 ∧
    pick (!Nat.ble 4 k) (readLE (storeLE 4 m (a + BitVec.ofNat 64 k) v) a 8) =
      pick (!Nat.ble 4 k) (readLE m a 8) := by
  have cases : k = 0 ∨ k = 4 := by omega
  rcases cases with rfl | rfl <;>
    simp (config := { decide := true }) only [readLE, storeLE, gap, pick, side,
      Bool.not_true, Bool.not_false, ↓reduceIte] <;>
    constructor <;> bv_decide

/-- A store of one byte. -/
theorem store_byte (m : Memory) (a v : Word) {k : Nat} (lt : k < 8) :
    pick (Nat.ble 4 k) (readLE (storeLE 1 m (a + BitVec.ofNat 64 k) v) a 8) =
      (pick (Nat.ble 4 k) (readLE m a 8) &&& ~~~(0xff#32 <<< (8 * (k % 4))) |||
        (v.truncate 32 &&& 0xff#32) <<< (8 * (k % 4))) ∧
    pick (!Nat.ble 4 k) (readLE (storeLE 1 m (a + BitVec.ofNat 64 k) v) a 8) =
      pick (!Nat.ble 4 k) (readLE m a 8) := by
  interval_cases k <;>
    simp (config := { decide := true }) only [readLE, storeLE, gap, pick, side,
      Bool.not_true, Bool.not_false, ↓reduceIte] <;>
    constructor <;> bv_decide

end Cell

end BtcLean.Impl.ISA.Reflect
