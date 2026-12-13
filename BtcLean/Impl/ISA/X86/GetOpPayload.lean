import BtcLean.Impl.ISA.Core.Area
import BtcLean.Impl.ISA.X86.Tactic
import BtcLean.Impl.ISA.TokenizerImages

/-!
  # The x86-64 GetScriptOp payload check

  The code checks the low 32 bits of the address
  difference. The JS after CMP tests its sign and the following JB tests
  the unsigned length. Both comparisons use the same subtraction.

  Checked claims:
  * A short payload returns zero at the guard check with opcode 255.
  * A complete payload reaches the vector test. With null output the
    reader advances the iterator and publishes the opcode. Otherwise
    it reaches the capacity check with the exact span to copy.
-/

namespace BtcLean.Impl.ISA.X86.GetOp

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 8192

/-- The body keeps RSP, the iterator and opcode references and the optional
data argument in the same four registers. -/
def HeldAt (vec : Word) (w : Area) (r : Nat → Word) : Prop :=
  r 4 = w.sp ∧ r 5 = w.iter ∧ r 12 = w.dst ∧ r 3 = vec

/-- At the guard check, the iterator, opcode and result word represent
the Lean read. The frame and segment base remain available. -/
def AtGuard (vec : Word) (base : Word) (w : Area) (fs : Word) (m : Memory)
    (p : Word) (bytes : List UInt8) (s : State) : Prop :=
  s.pc = base + 322 ∧ HeldAt vec w s.regs ∧ s.fsBase = fs ∧ w.Kept m s.mem ∧
    ReadResult bytes p (readLE s.mem w.iter 8) (readLE s.mem w.dst 4) (s.regs 0)

/-- The counter requests the null-output specialization. -/
abbrev Held := HeldAt 0

/-- The counter reaches the guard check without requesting a copy. -/
abbrev Done := AtGuard 0

/-- With a non-null output vector the reader either reaches the guard
after a failure or non-push, or checks capacity for a complete push.
The latter case records the entire push and the remaining input. -/
def Parsed (vec base : Word) (w : Area) (fs : Word) (m : Memory)
    (p : Word) (bytes : List UInt8) (s : State) : Prop :=
  (AtGuard vec base w fs m p bytes s ∧
    (vec = 0 ∨ s.regs 0 = 0 ∨ ∃ op tail, bytes = op :: tail ∧ 78 < op.toNat)) ∨
  (vec ≠ 0 ∧ s.pc = base + 165 ∧ HeldAt vec w s.regs ∧ s.fsBase = fs ∧
    ∃ op tail k n, bytes = op :: tail ∧ op.toNat ≤ 78 ∧
      Payload op tail k n ∧ n ≤ (tail.drop k).length ∧
      w.Fields m s.mem (p + word (1 + k)) 0xff ∧ s.regs 14 = word op.toNat ∧
      s.regs 13 = p + word (1 + k) ∧ s.regs 1 = word n ∧ s.regs 15 = word n)

variable {vec base p stop q fs : Word} {w : Area} {m heap : Memory}
  {bytes tail : List UInt8} {op : UInt8} {k n : Nat}

private theorem addZero (x : Word) : x + 0 = x := BitVec.add_zero x
private theorem zeroAdd (x : Word) : 0 + x = x := BitVec.zero_add x

/-- A null argument rules out the copy branch. -/
theorem withoutCopy {s : State} (h : Arrives s (Parsed 0 base w fs m p bytes)) :
    Arrives s (Done base w fs m p bytes) := by
  obtain ⟨t, run, done | copy⟩ := h
  · exact ⟨t, run, done.1⟩
  · exact (copy.1 rfl).elim

/-- At a successful guard check, a null destination or an ordinary opcode
means the caller needs no payload bytes. -/
theorem noPush {s : State}
    (why : vec = 0 ∨ ∃ op tail, bytes = op :: tail ∧ 78 < op.toNat)
    (done : Arrives s (AtGuard vec base w fs m p bytes)) :
    Arrives s (Parsed vec base w fs m p bytes) := by
  obtain ⟨t, run, result⟩ := done
  exact ⟨t, run, .inl ⟨result, why.imp_right Or.inr⟩⟩

/-- The false branch reaches the common exit without changing either output. -/
theorem rejectAt (r : Nat → Word) (f : Flags) (layout : w.Layout base coreAMD64GetOp m p stop bytes)
    (held : HeldAt vec w r) (fields : w.Fields m heap q 0xff)
    (result : ReadResult bytes p q 0xff 0) :
    Arrives ⟨base + 320, r, f, heap, fs⟩ (Parsed vec base w fs m p bytes) := by
  have hm := layout.mapped fields.1
  x86_block hm 322
  refine ⟨_, .refl, .inl ⟨⟨rfl, held, rfl, fields.1, ?_⟩, .inr (.inl rfl)⟩⟩
  dsimp only
  rw [fields.2.1, fields.2.2]
  exact result

/-- The false branch reaches the common exit without changing either output. -/
theorem reject (r : Nat → Word) (f : Flags) (layout : w.Layout base coreAMD64GetOp m p stop bytes)
    (held : Held w r) (fields : w.Fields m heap q 0xff)
    (result : ReadResult bytes p q 0xff 0) :
    Arrives ⟨base + 320, r, f, heap, fs⟩ (Done base w fs m p bytes) := by
  exact withoutCopy (rejectAt _ _ layout held fields result)

/-- The successful branch publishes the opcode and returns one to the guard check. -/
theorem publishAt (r : Nat → Word) (f : Flags)
    (layout : w.Layout base coreAMD64GetOp m p stop bytes)
    (held : HeldAt vec w r) (fields : w.Fields m heap q 0xff)
    (code : r 14 = word op.toNat) (result : ReadResult bytes p q (word op.toNat) 1) :
    Arrives ⟨base + 271, r, f, heap, fs⟩ (AtGuard vec base w fs m p bytes) := by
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

/-- The successful branch publishes the opcode and returns one to the guard check. -/
theorem publish (r : Nat → Word) (f : Flags) (layout : w.Layout base coreAMD64GetOp m p stop bytes)
    (held : Held w r) (fields : w.Fields m heap q 0xff)
    (code : r 14 = word op.toNat) (result : ReadResult bytes p q (word op.toNat) 1) :
    Arrives ⟨base + 271, r, f, heap, fs⟩ (Done base w fs m p bytes) := by
  exact publishAt _ _ layout held fields code result

/-- A four-byte length with no high bits survives a 32-bit register write. -/
theorem low (bound : n < 2 ^ 32) :
    ((word n).truncate 32).zeroExtend 64 = word n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth_of_le (by decide)]
  simp [BitVec.truncate, word]
  omega

/-- The sign flag stays clear on the pointer difference. The unsigned
comparison then rejects exactly the lengths that exceed the payload. -/
theorem parsePayload (r : Nat → Word) (f : Flags)
    (layout : w.Layout base coreAMD64GetOp m p stop (op :: tail))
    (held : HeldAt vec w r) (fields : w.Fields m heap (p + word (1 + k)) 0xff)
    (push : vec ≠ 0 → op.toNat ≤ 78)
    (payload : Payload op tail k n) (code : r 14 = word op.toNat)
    (atData : r 13 = p + word (1 + k)) (last : r 0 = stop) (len : r 1 = word n) :
    Arrives ⟨base + 134, r, f, heap, fs⟩ (Parsed vec base w fs m p (op :: tail)) := by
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
    rw [held.2.2.2]
    by_cases null : vec = 0
    · rw [ite_eq_left (by simp [null])]
      x86_block hm
      simp only [zeroAdd, addZero, held.2.1, atData, len, low bound]
      apply noPush (.inl null)
      exact publishAt _ _ layout held (fields.advance layout.1 _) code (payload.complete fits)
    · rw [ite_eq_right (by simpa using null)]
      refine ⟨_, .refl, .inr ⟨null, rfl, held, rfl, op, tail, k, n, rfl, push null,
        payload, fits, fields, code, atData, ?_, ?_⟩⟩
      · exact len
      · change ((r 1).truncate 32).zeroExtend 64 = word n
        rw [len, low bound]
  · have lt := Nat.lt_of_not_le fits
    rw [decide_eq_true lt, ite_eq_left rfl]
    exact rejectAt _ _ layout held fields (payload.short lt)

/-- The sign flag stays clear on the pointer difference. The unsigned
comparison then rejects exactly the lengths that exceed the payload. -/
theorem payload (r : Nat → Word) (f : Flags)
    (layout : w.Layout base coreAMD64GetOp m p stop (op :: tail))
    (held : Held w r) (fields : w.Fields m heap (p + word (1 + k)) 0xff)
    (payload : Payload op tail k n) (code : r 14 = word op.toNat)
    (atData : r 13 = p + word (1 + k)) (last : r 0 = stop) (len : r 1 = word n) :
    Arrives ⟨base + 134, r, f, heap, fs⟩ (Done base w fs m p (op :: tail)) := by
  exact withoutCopy (parsePayload _ _ layout held fields (fun h => (h rfl).elim)
    payload code atData last len)

end BtcLean.Impl.ISA.X86.GetOp
