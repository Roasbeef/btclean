import BtcLean.Impl.ISA.RV64.Fetch
import BtcLean.Impl.ISA.X86.Chain.Host

/-!
  # Read-only data of Core on x86-64

  The compiler puts some operands of vector instructions into the read-only
  data of the program. A proof assumes that the loader mapped these bytes, as
  it does for the code.

  Checked claims:
  * `Constant.frozen`: the bytes stay the same as long as only writable bytes
    change.
  * `Constant.read`: a word has the value that the bytes of the binary give.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions imageWord read_image)
open BtcLean.Impl.ISA.RV64.Wide (Frozen)
open BtcLean.Impl.ISA.Symbolic
open Wide

/-- The bytes of a constant are in readable memory that is never written. -/
structure Constant (p : Permissions) (a : Word) (bytes : Array (BitVec 8)) (m : Memory) :
    Prop where
  /-- The constant is aligned and can be read. -/
  shown : Shown (reads p) 16 (a, bytes.size)
  /-- It is never written. -/
  fixed : Fixed (writes p) (a, bytes.size)
  /-- Its bytes are those of the binary. -/
  mapped : Mapped a bytes m

variable {p : Permissions} {a : Word} {bytes : Array (BitVec 8)} {m heap : Memory}

/-- The constant stays the same. -/
theorem Constant.frozen (h : Constant p a bytes m) (keep : Frozen p m heap) :
    Constant p a bytes heap :=
  { h with
    mapped := fun i lt => by
      rw [keep _ fun yes => h.fixed _ (hits_offset lt)
        ⟨(h.shown.read.2 i lt).1, yes⟩]
      exact h.mapped i lt }

/-- A word of a constant. -/
theorem Constant.read (h : Constant p a bytes m) (off n v : Nat)
    (value : (Nat.ble bytes.size (2 ^ 64) && Nat.ble (off + n) bytes.size &&
      Nat.beq (imageWord bytes off n) v) = true) :
    readLE m (a + BitVec.ofNat 64 off) n = BitVec.ofNat 64 v := by
  simp only [Bool.and_eq_true] at value
  obtain ⟨⟨fits, bound⟩, eq⟩ := value
  rw [read_image h.mapped (Nat.le_of_ble_eq_true fits) off n (Nat.le_of_ble_eq_true bound),
    ← Nat.eq_of_beq_eq_true eq, imageWord, BitVec.ofNat_toNat, BitVec.setWidth_eq]

end BtcLean.Impl.ISA.X86.Chain
