import BtcLean.Impl.ISA.X86.EvalPubKeyLaxLengthTag

/-!
  # Both INTEGERs under the lax rule

  The same cursor and total bound tie the high-bit test, length
  accumulation, payload and unconsumed suffix together.

  Checked claims:
  * Starting at either tag, the checked parser agrees with
    the independent INTEGER reader on every bounded suffix.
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

open BtcLean.Secp256k1

/-- With the correct tag already checked, a missing, truncated
or oversized length gives the same rejection as the lax reader. -/
theorem laxIntegerLength (code : Mapped base coreAMD64ParseDerLax m)
    (ex : UserSpan p.executable base coreAMD64ParseDerLax.size)
    (src : r 5 = data) (len : r 3 = word total) (read : UserSpan p.readable data total)
    (start : r (scanCount first) = word off) (zero : r 0 = 0)
    (h : LaxSuffix m data total (off + 1) a) :
    CheckedArrives p ⟨base + tagNext first, r, f, m, fs⟩ (fun t =>
      t.mem = m ∧ t.fsBase = fs ∧
      IntegerAt first base data r m total (Der.readInteger (2 :: a)) t) := by
  cases a with
  | nil =>
    have last : off + 1 = total := h.size
    have ends : r (scanCount first) + 1 = r 3 := by
      rw [start, len, ← last]
      exact (BitVec.ofNat_add off 1).symm
    exact lengthMissing code ex zero ends
  | cons tag rest =>
    obtain ⟨ok, i, steps, mem, thread, pc, value, pos, width, held⟩ :=
      lengthPresent (f := f) (fs := fs) code ex src len read start h
    by_cases small : tag.toNat < 128
    · rw [ite_eq_left small] at pc
      obtain ⟨_, t, next, same, fs', result⟩ :=
        shortRead (f := i.flags) (fs := fs) code ex (held.1.trans len) pos width h.next small
      rw [← pc, ← mem, ← thread] at next
      exact ⟨ok, t, steps.trans next, same, fs', result.before held⟩
    rw [ite_eq_right small] at pc
    obtain ⟨_, t, next, same, fs', result⟩ :=
      longRead (f := i.flags) (fs := fs) code ex (held.2.2.1.trans src) (held.1.trans len)
        read pos width (value.trans zero) h.next (by omega)
    rw [← pc, ← mem, ← thread] at next
    exact ⟨ok, t, steps.trans next, same, fs', result.before held⟩

/-- The two measured tag and length paths produce precisely the
original content bytes and suffix or the checked failure return. -/
theorem laxInteger (code : Mapped base coreAMD64ParseDerLax m)
    (ex : UserSpan p.executable base coreAMD64ParseDerLax.size)
    (src : r 5 = data) (len : r 3 = word total) (read : UserSpan p.readable data total)
    (start : r (scanCount first) = word off) (h : LaxSuffix m data total off a) :
    CheckedArrives p ⟨base + tagTest first, r, f, m, fs⟩ (fun t =>
      t.mem = m ∧ t.fsBase = fs ∧
      IntegerAt first base data r m total (Der.readInteger a) t) := by
  cases a with
  | nil =>
    have last : off = total := h.size
    exact tagMissing code ex (start.trans ((congrArg word last).trans len.symm))
  | cons tag rest =>
    obtain ⟨ok, i, steps, mem, thread, decision⟩ :=
      tagPresent (f := f) (fs := fs) code ex src len read start h
    by_cases good : tag = 2
    · subst tag
      rw [ite_eq_left rfl] at decision
      obtain ⟨pc, regs⟩ := decision
      have held : LengthSaved first r i.regs := by
        rw [regs]
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩
      obtain ⟨_, t, next, same, fs', result⟩ :=
        laxIntegerLength (r := i.regs) (first := first) (f := i.flags) (fs := fs)
          code ex (held.2.2.1.trans src) (held.1.trans len) read
          (by rw [regs]; cases first <;> exact start) (by rw [regs]; rfl) h.next
      rw [← pc, ← mem, ← thread] at next
      exact ⟨ok, t, steps.trans next, same, fs', result.before held⟩
    rw [ite_eq_right good] at decision
    refine ⟨ok, i, steps, mem, thread, ?_⟩
    rw [Der.readInteger, ite_eq_right good]
    exact decision

end BtcLean.Impl.ISA.X86.Eval.PubKey
