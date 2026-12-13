import BtcLean.Impl.ISA.Core.Area
import BtcLean.Impl.ISA.X86.Tactic
import BtcLean.Impl.ISA.TokenizerImages

/-!
  # The x86-64 GetScriptOp payload check

  With null data output the code checks the low 32 bits of the address
  difference. The JS after CMP tests its sign and the following JB tests
  the unsigned length. Both comparisons use the same subtraction.

  Checked claims:
  * A short payload returns zero at the guard check with opcode 255.
  * A complete payload advances the iterator, publishes the opcode and
    reaches the guard check with one in RAX.
-/

namespace BtcLean.Impl.ISA.X86.GetOp

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 8192

/-- The body keeps RSP, the iterator and opcode references and the null
data argument in the same four registers. -/
def Held (w : Area) (r : Nat → Word) : Prop :=
  r 4 = w.sp ∧ r 5 = w.iter ∧ r 12 = w.dst ∧ r 3 = 0

/-- At the guard check, the iterator, opcode and result word represent
the Lean read. The frame and segment base remain available. -/
def Done (base : Word) (w : Area) (fs : Word) (m : Memory)
    (p : Word) (bytes : List UInt8) (s : State) : Prop :=
  s.pc = base + 322 ∧ Held w s.regs ∧ s.fsBase = fs ∧ w.Kept m s.mem ∧
    ReadResult bytes p (readLE s.mem w.iter 8) (readLE s.mem w.dst 4) (s.regs 0)

variable {base p stop q fs : Word} {w : Area} {m heap : Memory}
  {bytes tail : List UInt8} {op : UInt8} {k n : Nat}

private theorem addZero (x : Word) : x + 0 = x := BitVec.add_zero x
private theorem zeroAdd (x : Word) : 0 + x = x := BitVec.zero_add x

/-- The false branch reaches the common exit without changing either output. -/
theorem reject (r : Nat → Word) (f : Flags) (layout : w.Layout base coreAMD64GetOp m p stop bytes)
    (held : Held w r) (fields : w.Fields m heap q 0xff)
    (result : ReadResult bytes p q 0xff 0) :
    Arrives ⟨base + 320, r, f, heap, fs⟩ (Done base w fs m p bytes) := by
  have hm := layout.mapped fields.1
  x86_block hm 322
  refine ⟨_, .refl, rfl, held, rfl, fields.1, ?_⟩
  dsimp only
  rw [fields.2.1, fields.2.2]
  exact result

/-- The successful branch publishes the opcode and returns one to the guard check. -/
theorem publish (r : Nat → Word) (f : Flags) (layout : w.Layout base coreAMD64GetOp m p stop bytes)
    (held : Held w r) (fields : w.Fields m heap q 0xff)
    (code : r 14 = word op.toNat) (result : ReadResult bytes p q (word op.toNat) 1) :
    Arrives ⟨base + 271, r, f, heap, fs⟩ (Done base w fs m p bytes) := by
  have hm := layout.mapped fields.1
  x86_block hm
  simp only [held.2.2.1, code, addZero, zeroAdd]
  have final := fields.commit layout.1 op
  have image := layout.mapped final.1
  x86_block image
  refine ⟨_, .refl, rfl, held, rfl, final.1, ?_⟩
  dsimp only
  rw [final.2.1, final.2.2]
  exact result

/-- A four-byte length with no high bits survives a 32-bit register write. -/
theorem low (bound : n < 2 ^ 32) :
    ((word n).truncate 32).zeroExtend 64 = word n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth_of_le (by decide)]
  simp [BitVec.truncate, word]
  omega

/-- The sign flag stays clear on the pointer difference. The unsigned
comparison then rejects exactly the lengths that exceed the payload. -/
theorem payload (r : Nat → Word) (f : Flags)
    (layout : w.Layout base coreAMD64GetOp m p stop (op :: tail))
    (held : Held w r) (fields : w.Fields m heap (p + word (1 + k)) 0xff)
    (payload : Payload op tail k n) (code : r 14 = word op.toNat)
    (atData : r 13 = p + word (1 + k)) (last : r 0 = stop) (len : r 1 = word n) :
    Arrives ⟨base + 134, r, f, heap, fs⟩ (Done base w fs m p (op :: tail)) := by
  have hm := layout.mapped fields.1
  have full := layout.view fields.1
  have rest : ScriptRange heap (p + word (1 + k)) stop (tail.drop k) := by
    have fit := payload.2.1
    have view := full.drop (show 1 + k ≤ (op :: tail).length by simp; omega)
    simpa only [Nat.add_comm 1, List.drop_succ_cons] using view
  have small := rest.bound
  have bound := payload.2.2.1
  x86_block hm
  rw [last, atData, rest.signed, ite_eq_right (by simp)]
  x86_block hm
  rw [len, rest.unsigned, low bound]
  rw [word, word, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : (tail.drop k).length < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]
  by_cases fits : n ≤ (tail.drop k).length
  · rw [decide_eq_false (Nat.not_lt.mpr fits), ite_eq_right (by decide : false ≠ true)]
    x86_block hm
    rw [held.2.2.2, ite_eq_left (by decide)]
    x86_block hm
    simp only [zeroAdd, addZero, held.2.1, atData, len, low bound]
    exact publish _ _ layout held (fields.advance layout.1 _) code (payload.complete fits)
  · have lt := Nat.lt_of_not_le fits
    rw [decide_eq_true lt, ite_eq_left rfl]
    exact reject _ _ layout held fields (payload.short lt)

end BtcLean.Impl.ISA.X86.GetOp
