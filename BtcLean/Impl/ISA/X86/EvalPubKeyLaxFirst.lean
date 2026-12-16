import BtcLean.Impl.ISA.X86.EvalPubKeyLaxEmpty

/-!
  # The x86-64 first INTEGER of any valid lax encoding

  The first measured field can have arbitrary padding or no bytes
  at all. The two cases rejoin at the slot copy or the overflow site.

  Checked claims:
  * The significant payload starts exactly after the measured
    padding, with the second offset and length preserved.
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

/-- The checked first scan reaches the exact significant length and
offset or the no-copy branch if the field is empty. -/
theorem laxFirst (code : Mapped base coreAMD64ParseDerLax m)
    (ex : UserSpan p.executable base coreAMD64ParseDerLax.size)
    (src : r 5 = data) (read : UserSpan p.readable data total)
    (start : r 1 = word off) (count : r 2 = word (z + a.length))
    (payload : FieldAt m (data + word off) (shortContent a z))
    (bound : off + z + a.length ≤ total) (fit : total ≤ 520)
    (head : a.head? ≠ some 0) :
    CheckedArrives p ⟨base + 271, r, f, m, fs⟩ (fun t =>
      t.pc = base + strictSite true a.length ∧ t.mem = m ∧ t.fsBase = fs ∧
      t.regs = put (put r 1 (word (off + z))) 2 (word a.length)) := by
  by_cases empty : z + a.length = 0
  · have nopad : z = 0 := by omega
    have none : a = [] := List.length_eq_zero_iff.mp (by omega)
    subst z a
    obtain ⟨ok, i, step, site, same, thread, words⟩ :=
      firstEmpty (r := r) (f := f) (fs := fs) code ex count
    refine ⟨ok, i, step, site, same, thread, ?_⟩
    rw [words]
    funext j
    simp only [put]
    split_ifs with eq1 eq2
    · rw [eq1]; exact count
    · rw [eq2]; exact start
    rfl
  have pos : r 2 ≠ 0 := by
    rw [count]
    intro h
    have := congrArg BitVec.toNat h
    simp [word] at this
    omega
  obtain ⟨ok, i, step, site, same, thread, words⟩ :=
    startFirst (f := f) (fs := fs) code ex pos
  obtain ⟨_, j, run, pc, heap, tls, after⟩ :=
    laxScan (first := true) (f := i.flags) (fs := fs) code ex src read start count
      payload bound fit (by omega) head
  change i.pc = base + scanTest true at site
  rw [← site, ← words, ← same, ← thread] at run
  exact ⟨ok, j, step.trans run, pc, heap, tls, after⟩

end BtcLean.Impl.ISA.X86.Eval.PubKey
