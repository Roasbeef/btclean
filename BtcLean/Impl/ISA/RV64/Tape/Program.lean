import BtcLean.Impl.ISA.RV64.Tape.Pool
import BtcLean.Impl.ISA.RV64.Reflect.CodeLoaded
import BtcLean.Impl.ISA.RV64.Reflect.WideRun

/-!
  # The code and the constants of some functions

  Checked claims:
  * The code and the constants stay in memory.
  * Fewer writable bytes are fine.
-/

namespace BtcLean.Impl.ISA.RV64.Tape

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Reflect (CodeNumeral)
open BtcLean.Impl.ISA.Tape
open Wide (Frozen)

/-- Some functions of a binary. -/
structure Program where
  /-- The code of each function. -/
  texts : List CodeNumeral
  /-- The constant tables. -/
  pools : List Pool

namespace Program

/-- The memory has the code and the constants. -/
def Loaded (P : Program) (g : Nat → Word) (m : Memory) : Prop :=
  (∀ c ∈ P.texts, Btcd.RiscV.Text.Mapped (BitVec.ofNat 64 c.base) c.bytes m) ∧
    ∀ e ∈ P.pools, ∀ (k : Nat) (c : Content), e.row[k]? = some c →
      readLE m (e.address g + BitVec.ofNat 64 (8 * k)) 8 = worth g c

/-- The code can run, no one writes to the constants, and nothing lies at the address zero. -/
def Permitted (P : Program) (g : Nat → Word) (p : Permissions) : Prop :=
  (¬p.readable 0 ∧ ∀ c ∈ P.texts, Span p.executable (BitVec.ofNat 64 c.base) c.bytes.size) ∧
    ∀ e ∈ P.pools, Span (fun x => p.readable x ∧ ¬p.writable x) (e.address g)
      (8 * e.row.length) ∧ (e.address g).toNat % 8 = 0

variable {P : Program} {p q : Permissions} {m heap : Memory} {c : CodeNumeral}
  {g : Nat → Word}

theorem text (loaded : P.Loaded g m) (fine : P.Permitted g p) (mem : c ∈ P.texts) : c.Loaded p m :=
  ⟨loaded.1 c mem, fine.1.2 c mem⟩

private theorem read_same {a : Word} {n : Nat} (same : ∀ b < n,
    heap (a + BitVec.ofNat 64 b) = m (a + BitVec.ofNat 64 b)) :
    readLE heap a n = readLE m a n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [readLE, readLE, ih fun b lt => same b (by omega), same n (by omega)]

/-- The code and the constants stay in memory. -/
theorem Loaded.frozen (loaded : P.Loaded g m) (fine : P.Permitted g p) (same : Frozen p m heap) :
    P.Loaded g heap := by
  refine ⟨fun c mem => ((text loaded fine mem).frozen same).mapped, fun e mem k v eq => ?_⟩
  rw [← loaded.2 e mem k v eq]
  have lt := (List.getElem?_eq_some_iff.mp eq).1
  refine read_same fun b small => same _ ?_
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact ((fine.2 e mem).1.2 (8 * k + b) (by omega)).2

/-- Fewer writable bytes are fine. -/
theorem Permitted.fewer (fine : P.Permitted g p) (run : ∀ x, p.executable x → q.executable x)
    (read : ∀ x, p.readable x ↔ q.readable x) (write : ∀ x, q.writable x → p.writable x) :
    P.Permitted g q :=
  ⟨⟨fun h => fine.1.1 ((read 0).mpr h), fun c mem => (fine.1.2 c mem).mono run⟩,
    fun e mem => ⟨(fine.2 e mem).1.mono fun x ⟨one, two⟩ =>
      ⟨(read x).mp one, fun w => two (write x w)⟩, (fine.2 e mem).2⟩⟩

end Program

end BtcLean.Impl.ISA.RV64.Tape
