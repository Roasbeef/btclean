import BtcLean.Impl.ISA.X86.EvalPubKeyLaxHeaders
import BtcLean.Impl.ISA.X86.EvalPubKeyStrictScan

/-!
  # Scanning arbitrary x86-64 INTEGER padding

  The measured field may consist solely of zeros. The final zero
  exits the loop without inspecting the following byte.

  Checked claims:
  * Both scan loops skip precisely the leading zeros and reach
    the copy or overflow site determined by the significant length.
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

open private positiveHead dropsZero from BtcLean.Impl.ISA.X86.EvalPubKeyShortScan

/-- With a significant first byte, the measured remaining width
alone selects copying or the overflow exit. -/
theorem significant (code : Mapped base coreAMD64ParseDerLax m)
    (ex : UserSpan p.executable base coreAMD64ParseDerLax.size)
    (src : r 5 = data) (read : UserSpan p.readable data total)
    (start : r (scanStart first) = word off) (count : r (scanCount first) = word a.length)
    (field : FieldAt m (data + word off) a)
    (bound : off + a.length ≤ total) (fit : total ≤ 520)
    (size : 0 < a.length) (head : a.head? ≠ some 0) :
    CheckedArrives p ⟨base + scanTest first, r, f, m, fs⟩ (fun t =>
      t.pc = base + strictSite first a.length ∧ t.mem = m ∧ t.fsBase = fs ∧ t.regs = r) := by
  have access := read.field off 1 (by omega)
  have byte := positiveHead field size head
  unfold strictSite
  split
  · exact scanEnd code ex src start count access byte (by simp [word]; omega)
  exact scanOverflow code ex src start count access byte (by simp [word]; omega)

/-- Every nonempty lax field reaches the measured significant width
and offset, even if all its bytes are skipped as padding. -/
theorem laxScan (code : Mapped base coreAMD64ParseDerLax m)
    (ex : UserSpan p.executable base coreAMD64ParseDerLax.size)
    (src : r 5 = data) (read : UserSpan p.readable data total)
    (start : r (scanStart first) = word off) (count : r (scanCount first) = word (z + a.length))
    (payload : FieldAt m (data + word off) (shortContent a z))
    (bound : off + z + a.length ≤ total) (fit : total ≤ 520)
    (size : 0 < z + a.length) (head : a.head? ≠ some 0) :
    CheckedArrives p ⟨base + scanTest first, r, f, m, fs⟩ (fun t =>
      t.pc = base + strictSite first a.length ∧ t.mem = m ∧ t.fsBase = fs ∧
      t.regs = put (put r (scanStart first) (word (off + z)))
        (scanCount first) (word a.length)) := by
  induction z generalizing r f off with
  | zero =>
    have h : FieldAt m (data + word off) a := payload
    obtain ⟨ok, t, path, pc, mem, thread, regs⟩ :=
      significant (f := f) (fs := fs) code ex src read start (by simpa using count)
        h (by omega) fit (by omega) head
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
    by_cases done : z + a.length = 0
    · have none : a = [] := List.length_eq_zero_iff.mp (by omega)
      have last : z = 0 := by omega
      subst a z
      exact scanLastZero code ex src start count (read.field off 1 (by simp at bound; omega)) zero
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
      ih (f := t.flags) source next remaining tail (by omega) (by omega)
    rw [← pc, ← mem, ← thread] at steps
    refine ⟨ok, u, path.trans steps, endPc, endMem, endThread, ?_⟩
    rw [endRegs, regs, show off + 1 + z = off + (z + 1) by omega]
    funext j
    simp only [put]
    split_ifs <;> rfl

end BtcLean.Impl.ISA.X86.Eval.PubKey
