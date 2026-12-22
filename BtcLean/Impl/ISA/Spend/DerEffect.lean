import BtcLean.Impl.ISA.Spend.DerFields
import BtcLean.Impl.ISA.RV64.EngineResponderBox

/-!
  # The argument spills and private stack of the Go error conversion

  Both calls reserve the two argument words immediately above the
  link. The response may replace every byte below the incoming stack
  pointer down to the goroutine guard.

  Checked claims:
  * The private bytes and two spills cannot disturb any disjoint read.
  * A completed three-word copy outside those ranges retains its fields.
-/

namespace BtcLean.Impl.ISA.Spend.DerFailure

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open RV64.EngineWitness (copyError)
open Scan (Framed)

variable {sp a src dest : Word} {n : Nat} {m raw : Memory}

/-- The service may use every byte up to the saved return address. -/
def stackSize (sp : Word) : Nat := sp.toNat - 0x7000

/-- The callee spills the descriptor and the address of its local source. -/
def arguments (m : Memory) (sp desc src : Word) : Memory :=
  storeLE 8 (storeLE 8 m (sp + 8) desc) (sp + 16) src

/-- The input memory here is the responder's completed heap copy. -/
def effect (sp desc src : Word) (scratch raw : Memory) : Memory :=
  fun x => if (x - 0x7000).toNat < stackSize sp then scratch x else arguments raw sp desc src x

/-- The callee's arbitrary private stack cannot modify the caller's spill slots. -/
theorem effect_frame (sp desc src : Word) (scratch raw : Memory) :
    Framed (arguments raw sp desc src) (effect sp desc src scratch raw) 0x7000 (stackSize sp) := by
  intro a n clear
  induction n with
  | zero => rw [readLE, readLE]
  | succ n ih =>
    rw [readLE, readLE, ih (fun j hj => clear j (by omega))]
    simp only [effect, ite_eq_right (Nat.not_lt.mpr (clear n (by omega)))]

/-- Reads outside the two argument slots and callee stack are unchanged. -/
theorem effect_read (sp desc src : Word) (scratch raw : Memory)
    (stack : DisjointRead 0x7000 (stackSize sp) a n)
    (first : DisjointRead (sp + 8) 8 a n) (second : DisjointRead (sp + 16) 8 a n) :
    readLE (effect sp desc src scratch raw) a n = readLE raw a n := by
  rw [effect_frame _ _ _ _ _ a n stack, arguments, second.read_store, first.read_store]

/-- The runtime copy modifies only its fresh 24-byte destination. -/
theorem copy_frame (m : Memory) (src dest : Word) :
    Framed m (copyError m src dest) dest 24 := by
  intro a n clear
  induction n with
  | zero => rw [readLE, readLE]
  | succ n ih =>
    rw [readLE, readLE, ih (fun j hj => clear j (by omega))]
    simp only [copyError, ite_eq_right (Nat.not_lt.mpr (clear n (by omega)))]

/-- Spilling both arguments and using arbitrary scratch preserves the converted object
when its destination is separate from the callee's stack and spill space. -/
theorem copies_effect {protect readable : Word → Prop}
    (copied : Copies protect readable m raw sp src dest) (desc : Word) (scratch : Memory)
    (lower : DisjointRead 0x7000 (stackSize sp) dest 24)
    (left : DisjointRead (sp + 8) 8 dest 24) (right : DisjointRead (sp + 16) 8 dest 24) :
    Copies protect readable m (effect sp desc src scratch raw) sp src dest := by
  refine ⟨copied.1, copied.2.1, copied.2.2.1, ?_⟩
  intro off fit
  exact (effect_read _ _ _ _ _ (by simpa using lower.field off.toNat 8 fit)
    (by simpa using left.field off.toNat 8 fit)
    (by simpa using right.field off.toNat 8 fit)).trans (copied.2.2.2 off fit)

end BtcLean.Impl.ISA.Spend.DerFailure
