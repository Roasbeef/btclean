import BtcLean.Impl.ISA.X86.EvalPubKeyLaxLengthNumeric

/-!
  # Choosing the length decoder

  The leading-zero loop supplies the significant digits to the
  two width checks. An exhausted loop uses the empty branch.

  Checked claims:
  * Either INTEGER uses exactly the measured significant digits
    for its length and rejects excess width before accumulation.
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

/-- The width check fails before accumulation exactly for four or
more significant length bytes. Smaller lengths use the measured fold. -/
theorem lengthSignificant (code : Mapped base coreAMD64ParseDerLax m)
    (ex : UserSpan p.executable base coreAMD64ParseDerLax.size)
    (src : r 5 = data) (len : r 3 = word total) (read : UserSpan p.readable data total)
    (start : r (scanStart first) = word off) (count : r (scanCount first) = word a.length)
    (field : FieldAt m (data + word off) a)
    (fit : off + a.length ≤ total) (bound : total ≤ 520)
    (pos : a ≠ []) (small : a.length ≤ 127) :
    CheckedArrives p ⟨base + lengthLimit first, r, f, m, fs⟩ (fun t =>
      t.mem = m ∧ t.fsBase = fs ∧ LengthResult first base r off total a t) := by
  obtain ⟨ok, i, compare, pc, mem, thread, regs⟩ :=
    lengthWidth (f := f) (fs := fs) code ex count small
  by_cases few : a.length < 4
  · rw [ite_eq_left few] at pc
    have pre : LengthSaved first r i.regs := by
      rw [regs]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩
    obtain ⟨_, t, trace, same, intact, result⟩ :=
      lengthNumeric (r := i.regs) (f := i.flags) (fs := fs) (first := first)
        code ex (by rw [regs]; exact src) (pre.1.trans len) read
        (by rw [regs]; cases first <;> exact start) (by rw [regs]; cases first <;> exact count)
        field fit bound pos few
    rw [← pc, ← mem, ← thread] at trace
    exact ⟨ok, t, compare.trans trace, same, intact, result.before pre⟩
  rw [ite_eq_right few] at pc
  refine ⟨ok, i, compare, mem, thread, ?_⟩
  rw [LengthResult, ite_eq_right (fun h => few h.1)]
  unfold LaxFailure
  rw [regs]
  exact ⟨pc, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The measured leading-zero count leaves exactly the significant
digits. Empty digits reach the zero-length branch without a byte read. -/
theorem lengthParsed (code : Mapped base coreAMD64ParseDerLax m)
    (ex : UserSpan p.executable base coreAMD64ParseDerLax.size)
    (src : r 5 = data) (len : r 3 = word total) (read : UserSpan p.readable data total)
    (start : r (scanStart first) = word off) (count : r (scanCount first) = word (z + a.length))
    (field : FieldAt m (data + word off) (shortContent a z))
    (fit : off + z + a.length ≤ total) (bound : total ≤ 520)
    (pos : 0 < z + a.length) (small : z + a.length ≤ 127) (head : a.head? ≠ some 0) :
    CheckedArrives p ⟨base + lengthTest first, r, f, m, fs⟩ (fun t =>
      t.mem = m ∧ t.fsBase = fs ∧ LengthResult first base r (off + z) total a t) := by
  obtain ⟨ok, i, scan, pc, mem, thread, regs⟩ :=
    lengthWalk (f := f) (fs := fs) code ex src read start count field fit small pos head
  have pre : LengthSaved first r i.regs := by
    rw [regs]
    cases first <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp [put, scanStart, scanCount]⟩
  have next : i.regs (scanStart first) = word (off + z) := by rw [regs]; cases first <;> rfl
  by_cases empty : a = []
  · subst a
    simp only [List.length_nil, ↓reduceIte] at pc
    obtain ⟨_, t, step, same, intact, result⟩ :=
      lengthEmpty (f := i.flags) (fs := fs) code ex next
    rw [← pc, ← mem, ← thread] at step
    refine ⟨ok, t, scan.trans step, same, intact, ?_⟩
    simpa [LengthResult, natOfBytes, show off + z ≤ total by omega] using result.before pre
  rw [ite_eq_right (mt List.length_eq_zero_iff.mp empty)] at pc
  have digits : FieldAt m (data + word (off + z)) a := by
    have h := (FieldAt.append.mp field).2
    rwa [List.length_replicate, BitVec.add_assoc, word, word, ← BitVec.ofNat_add] at h
  obtain ⟨_, t, trace, same, intact, result⟩ :=
    lengthSignificant (f := i.flags) (fs := fs) code ex (pre.2.2.1.trans src) (pre.1.trans len)
      read next (by rw [regs]; cases first <;> rfl) digits fit bound empty (by omega)
  rw [← pc, ← mem, ← thread] at trace
  exact ⟨ok, t, scan.trans trace, same, intact, result.before pre⟩

end BtcLean.Impl.ISA.X86.Eval.PubKey
