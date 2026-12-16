import BtcLean.Impl.ISA.X86.EvalPubKeyStrictLong
import BtcLean.Impl.ISA.X86.EvalPubKeyShortScan

/-!
  # The strict INTEGER scan

  Both sites test the original significant byte. A single optional
  sign byte is consumed first. A zero INTEGER exhausts the scan.

  Checked claims:
  * The measured significant count selects the exact continuation.
-/

namespace BtcLean.Impl.ISA.X86.Eval.PubKey

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)
open VectorFrame (zeroAdd addZero)
open BtcLean.Impl.ISA.Core.SecpParse
open BtcLean.Impl.ISA.Scan (Framed)
set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {f : Flags} {r : Nat → Word}
  {base fs data : Word} {first : Bool} {a : List UInt8} {off total z : Nat}

open private positiveHead dropsZero from BtcLean.Impl.ISA.X86.EvalPubKeyShortScan

/-- A measured strict INTEGER with an optional sign byte reaches
the copy or overflow site, including the zero-length copy. -/
theorem strictScan (code : Mapped base coreAMD64ParseDerLax m)
    (ex : UserSpan p.executable base coreAMD64ParseDerLax.size)
    (src : r 5 = data) (read : UserSpan p.readable data total)
    (start : r (scanStart first) = word off) (count : r (scanCount first) = word (z + a.length))
    (payload : FieldAt m (data + word off) (shortContent a z))
    (bound : off + z + a.length ≤ total) (fit : total < 130)
    (shape : StrictPart a z) :
    CheckedArrives p ⟨base + scanTest first, r, f, m, fs⟩ (fun t =>
      t.pc = base + strictSite first a.length ∧ t.mem = m ∧ t.fsBase = fs ∧
      t.regs = put (put r (scanStart first) (word (off + z)))
        (scanCount first) (word a.length)) := by
  by_cases small : a.length ≤ 32
  · rw [strictSite, ite_eq_left small]
    by_cases positive : 0 < a.length
    · exact scanPadded code ex src read start count payload bound fit ⟨positive, small⟩ shape.2.2
    obtain ⟨one, pos, _⟩ := shape
    have empty : a = [] := List.length_eq_zero_iff.mp (by omega)
    have pad : z = 1 := by omega
    subst a z
    exact scanLastZero code ex src start count (read.field off 1 (by simp at bound; omega))
      (dropsZero payload).1
  rw [strictSite, ite_eq_right small]
  obtain ⟨one, _, head⟩ := shape
  have positive : 0 < a.length := by omega
  have large : 32 < (word a.length).toNat := by simp [word]; omega
  cases z with
  | zero =>
    rw [Nat.zero_add] at count
    obtain ⟨ok, t, path, pc, mem, thread, regs⟩ :=
      scanOverflow (f := f) (fs := fs) code ex src start count (read.field off 1 (by omega))
        (positiveHead (show FieldAt m (data + word off) a from payload) positive head) large
    refine ⟨ok, t, path, pc, mem, thread, ?_⟩
    rw [regs]
    funext j
    simp only [put]
    split_ifs with eq1 eq2
    · rw [eq1, count]
    · rw [eq2, start, Nat.add_zero]
    rfl
  | succ z =>
    obtain rfl : z = 0 := by omega
    obtain ⟨zero, tail⟩ := dropsZero payload
    have more : word (1 + a.length) ≠ 1 := by
      intro eq
      have := congrArg BitVec.toNat eq
      simp [word] at this
      omega
    obtain ⟨ok, t, path, pc, mem, thread, regs⟩ :=
      scanZero (f := f) (fs := fs) code ex src start count (read.field off 1 (by omega)) zero more
    have out : t.regs =
        put (put r (scanStart first) (word (off + 1))) (scanCount first) (word a.length) := by
      rw [regs, show (1 : Word) = word 1 from rfl, Tokenizer.word_sub (by omega)]
      rw [show 1 + a.length - 1 = a.length by omega, word, word, ← BitVec.ofNat_add]
    have source : t.regs 5 = data := by rw [out]; cases first <;> exact src
    have next : t.regs (scanStart first) = word (off + 1) := by rw [out]; cases first <;> rfl
    have left : t.regs (scanCount first) = word a.length := by rw [out]; cases first <;> rfl
    obtain ⟨_, u, steps, site, heap, kept, equal⟩ :=
      scanOverflow (f := t.flags) (fs := fs) code ex source next left
        (read.field (off + 1) 1 (by omega)) (positiveHead tail positive head) large
    rw [← pc, ← mem, ← thread] at steps
    exact ⟨ok, u, path.trans steps, site, heap, kept, equal.trans out⟩

end BtcLean.Impl.ISA.X86.Eval.PubKey
