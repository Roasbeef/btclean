import BtcLean.Impl.ISA.X86.EvalPubKeyLaxLengthByte

/-!
  # The full big-endian length loop

  The measured address of the first byte after the field controls
  the number of iterations. The loop reads at most three bytes.

  Checked claims:
  * Both loops return the independent big-endian value after
    exactly the supplied digits.
-/

namespace BtcLean.Impl.ISA.X86.Eval.PubKey

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Core.SecpParse
open BtcLean.Secp256k1 (natOfBytes)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {f : Flags} {r : Nat → Word}
  {base fs data : Word} {first : Bool} {a b body : List UInt8}
  {off total z : Nat}

/-- A byte from the measured field zero extends to its unsigned value. -/
theorem FieldAt.initialByte {byte : UInt8} (h : FieldAt m data (byte :: a)) :
    readLE m data 1 = word byte.toNat := by
  have head := h 0 (by simp)
  rw [show word 0 = 0#64 from rfl, BitVec.add_zero] at head
  rw [Btcd.RiscV.readByte, head]
  apply BitVec.eq_of_toNat_eq
  simp [word]

/-- The loop's checked back edge accounts for every byte of a
nonempty length field, accumulating the independent big-endian fold. -/
theorem lengthBytes {n : Nat} (code : Mapped base coreAMD64ParseDerLax m)
    (ex : UserSpan p.executable base coreAMD64ParseDerLax.size)
    (src : r 0 = data) (limit : r (lengthFence first) = data + word a.length)
    (acc : r (scanCount first) = word n) (read : UserSpan p.readable data a.length)
    (value : FieldAt m data a) (nonempty : a ≠ []) (small : a.length < 4) :
    CheckedArrives p ⟨base + lengthFold first, r, f, m, fs⟩ (fun t =>
      t.pc = base + lengthDone first ∧ t.mem = m ∧ t.fsBase = fs ∧
      t.regs (scanCount first) = word (a.foldl (fun v b => v * 256 + b.toNat) n) ∧
      t.regs (scanStart first) = r (scanStart first) ∧ LengthSaved first r t.regs) := by
  induction a generalizing data r f n with
  | nil => contradiction
  | cons b a ih =>
    obtain ⟨ok, t, step, pc, mem, thread, ptr, fence, sum, start, keep⟩ :=
      lengthByte (f := f) (fs := fs) code ex src limit acc
        (by simpa using read.field 0 1 (by simp)) value.initialByte
    by_cases empty : a = []
    · subst a
      rw [ite_eq_left (by rfl)] at pc
      exact ⟨ok, t, step, pc, mem, thread, sum, start, keep⟩
    have pos := List.length_pos_of_ne_nil empty
    have width : (b :: a).length = 1 + a.length := by simp [Nat.add_comm]
    have different : data + 1 ≠ data + word (b :: a).length := by
      intro eq
      have step := add_left_cancel eq
      have := congrArg BitVec.toNat step
      simp [word] at this
      simp at small
      omega
    rw [ite_eq_right different] at pc
    rw [width, word, BitVec.ofNat_add, ← BitVec.add_assoc] at fence
    obtain ⟨_, u, rest, endPc, endMem, endThread, done, anchor, saved⟩ :=
      ih (f := t.flags) ptr fence sum (read.field 1 _ (by simp; omega))
        (FieldAt.append.mp (show FieldAt m data ([b] ++ a) from value)).2
        empty (by simp at small; omega)
    rw [← pc, ← mem, ← thread] at rest
    exact ⟨ok, u, step.trans rest, endPc, endMem, endThread, done, anchor.trans start,
      keep.trans saved⟩

end BtcLean.Impl.ISA.X86.Eval.PubKey
