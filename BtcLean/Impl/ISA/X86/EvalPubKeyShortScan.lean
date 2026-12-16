import BtcLean.Impl.ISA.X86.EvalPubKeyShortEnd
import BtcLean.Impl.ISA.X86.EvalPubKeyDerInput
import BtcLean.Impl.ISA.Core.SecpShortPair

/-!
  # All leading zeros in the two x86-64 DER scans

  Each back edge consumes one actual input byte. The final comparison
  reads the first significant byte at the measured offset, leaving the
  input and the registers needed for the later copy in place.

  Checked claims:
  * Each padding run leaves the significant offset and length.
-/

namespace BtcLean.Impl.ISA.X86.Eval.PubKey

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)
open VectorFrame (zeroAdd addZero)
open BtcLean.Impl.ISA.Core.SecpParse

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {f : Flags} {r : Nat → Word}
  {base fs data : Word} {first : Bool} {a : List UInt8} {off total z : Nat}

private theorem positiveHead (h : FieldAt m data a) (pos : 0 < a.length)
    (head : a.head? ≠ some 0) : m data ≠ 0 := by
  cases a with
  | nil => contradiction
  | cons x xs =>
    have byte := h 0 (by simp)
    simp only [word, BitVec.add_zero, List.getElem_cons_zero] at byte
    intro zero
    apply head
    rw [List.head?_cons, Option.some.injEq, ← UInt8.toBitVec_inj]
    exact byte.symm.trans zero

private theorem dropsZero (h : FieldAt m (data + word off) (shortContent a (z + 1))) :
    m (data + word off) = 0 ∧ FieldAt m (data + word (off + 1)) (shortContent a z) := by
  have eq : shortContent a (z + 1) = [0] ++ shortContent a z := by
    simp [shortContent, List.replicate_succ]
  rw [eq, FieldAt.append] at h
  have head := h.1 0 (by decide)
  rw [show word 0 = 0#64 from rfl, BitVec.add_zero] at head
  refine ⟨head, ?_⟩
  rw [word, BitVec.ofNat_add, ← BitVec.add_assoc]
  exact h.2

/-- Scanning either payload skips all its encoded leading zeros and
preserves the first nonzero byte for the corresponding field copy. -/
theorem scanPadded (code : Mapped base coreAMD64ParseDerLax m)
    (ex : UserSpan p.executable base coreAMD64ParseDerLax.size)
    (src : r 5 = data) (read : UserSpan p.readable data total)
    (start : r (scanStart first) = word off) (count : r (scanCount first) = word (z + a.length))
    (payload : FieldAt m (data + word off) (shortContent a z))
    (bound : off + z + a.length ≤ total) (fit : total < 130)
    (size : 0 < a.length ∧ a.length ≤ 32) (head : a.head? ≠ some 0) :
    CheckedArrives p ⟨base + scanTest first, r, f, m, fs⟩ (fun t =>
      t.pc = base + copySite first ∧ t.mem = m ∧ t.fsBase = fs ∧
      t.regs = put (put r (scanStart first) (word (off + z)))
        (scanCount first) (word a.length)) := by
  induction z generalizing r f off with
  | zero =>
    have h : FieldAt m (data + word off) a := payload
    obtain ⟨ok, t, path, pc, mem, thread, regs⟩ :=
      scanEnd (f := f) (fs := fs) code ex src start count
        (read.field off 1 (by omega)) (positiveHead h size.1 head) (by simp [word]; omega)
    refine ⟨ok, t, path, pc, mem, thread, ?_⟩
    rw [Nat.zero_add] at count
    rw [regs]
    funext j
    simp only [put]
    split_ifs with eq1 eq2
    · rw [eq1, count]
    · rw [eq2, start, Nat.add_zero]
    rfl
  | succ z ih =>
    obtain ⟨zero, tail⟩ := dropsZero payload
    have more : word (z + 1 + a.length) ≠ 1 := by
      intro eq
      have := congrArg BitVec.toNat eq
      simp [word] at this
      omega
    obtain ⟨ok, t, path, pc, mem, thread, regs⟩ :=
      scanZero (f := f) (fs := fs) code ex src start count
        (read.field off 1 (by omega)) zero more
    have source : t.regs 5 = data := by rw [regs]; cases first <;> exact src
    have next : t.regs (scanStart first) = word (off + 1) := by
      rw [regs]
      cases first <;> exact (BitVec.ofNat_add off 1).symm
    have remaining : t.regs (scanCount first) = word (z + a.length) := by
      rw [regs, put_apply, ite_eq_left rfl]
      rw [show (1 : Word) = word 1 from rfl, Tokenizer.word_sub (by omega)]
      congr 1
      omega
    obtain ⟨_, u, steps, endPc, endMem, endThread, endRegs⟩ :=
      ih (f := t.flags) source next remaining tail (by omega)
    rw [← pc, ← mem, ← thread] at steps
    refine ⟨ok, u, path.trans steps, endPc, endMem, endThread, ?_⟩
    rw [endRegs, regs, show off + 1 + z = off + (z + 1) by omega]
    funext j
    simp only [put]
    split_ifs <;> rfl

end BtcLean.Impl.ISA.X86.Eval.PubKey
