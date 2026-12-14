import BtcLean.Crypto.Ripemd160
import BtcLean.Impl.ISA.Initial

/-!
  # The Go RIPEMD-160 state for a single 32-byte input

  The state has five little-endian words, a 64-byte block buffer,
  four padding bytes and two counters. No compression has occurred
  before Sum. Only the occupied buffer prefix must be initialized.

  Checked claims:
  * The five active words match Lean's RIPEMD-160 initialization vector.
  * Both the initial and the buffered state survive any disjoint write.
-/

namespace BtcLean.Impl.ISA.Ripemd

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {m heap : Memory} {ctx src len dest base : Word} {bytes : List UInt8} {size : Nat}

/-- The five chaining words retain the IV and both counters give
the length of the entire pending message. -/
def StateAt (m : Memory) (ctx n : Word) : Prop :=
  readLE m ctx 4 = 0x67452301 ∧
  readLE m (ctx + 4) 4 = 0xefcdab89 ∧
  readLE m (ctx + 8) 4 = 0x98badcfe ∧
  readLE m (ctx + 12) 4 = 0x10325476 ∧
  readLE m (ctx + 16) 4 = 0xc3d2e1f0 ∧
  readLE m (ctx + 88) 8 = n ∧ readLE m (ctx + 96) 8 = n

/-- With zero block usage the caller need not supply any previous buffer bytes. -/
def Initial (m : Memory) (ctx : Word) : Prop := StateAt m ctx 0

/-- The pending 32-byte message occupies the first half of the block buffer. -/
def Buffered (m : Memory) (ctx : Word) (bytes : List UInt8) : Prop :=
  StateAt m ctx 32 ∧ bytes.length = 32 ∧
  ∀ j (hj : j < bytes.length), m (ctx + 20 + word j) = bytes[j].toBitVec

/-- Each linked word equals its independent initial hash component. -/
theorem StateAt.words {n : Word} (state : StateAt m ctx n) (i : Fin 5) :
    readLE m (ctx + word (4 * i.val)) 4 =
      (Ripemd160.initialHash[i.val]'(by exact i.isLt)).toBitVec.zeroExtend 64 := by
  obtain ⟨a, b, c, d, e, _⟩ := state
  obtain ⟨j, hj⟩ := i
  have choices : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
  rcases choices with rfl | rfl | rfl | rfl | rfl
  · rw [show word (4 * (⟨0, hj⟩ : Fin 5).val) = 0#64 from rfl, BitVec.add_zero]
    exact a
  · exact b
  · exact c
  · exact d
  · exact e

/-- Disjoint stores preserve all five words and both pending counts. -/
theorem StateAt.after {n : Word} (state : StateAt m ctx n)
    (writes : Framed m heap base size) (apart : DisjointRead base size ctx 104) :
    StateAt heap ctx n := by
  obtain ⟨a, b, c, d, e, used, total⟩ := state
  have same (off k : Nat) (fit : off + k ≤ 104) := writes _ _ (apart.field off k fit)
  have first := same 0 4 (by decide)
  rw [BitVec.add_zero] at first
  exact ⟨first.trans a, (same 4 4 (by decide)).trans b, (same 8 4 (by decide)).trans c,
    (same 12 4 (by decide)).trans d, (same 16 4 (by decide)).trans e,
    (same 88 8 (by decide)).trans used, (same 96 8 (by decide)).trans total⟩

/-- Disjoint stores keep an empty initialized digest ready for Write. -/
theorem Initial.after (init : Initial m ctx)
    (writes : Framed m heap base size) (apart : DisjointRead base size ctx 104) :
    Initial heap ctx :=
  StateAt.after init writes apart

/-- Disjoint stores preserve the pending message, including every occupied byte. -/
theorem Buffered.after (run : Buffered m ctx bytes)
    (writes : Framed m heap base size) (apart : DisjointRead base size ctx 104) :
    Buffered heap ctx bytes := by
  refine ⟨run.1.after writes apart, run.2.1, fun j hj => ?_⟩
  exact (writes.byte (apart.field 20 bytes.length (by rw [run.2.1]; decide)) hj).trans
    (run.2.2 j hj)

end BtcLean.Impl.ISA.Ripemd
