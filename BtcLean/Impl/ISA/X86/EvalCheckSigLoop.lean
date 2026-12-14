import BtcLean.Impl.ISA.X86.EvalCheckSigByte

/-!
  # The inline x86-64 copy of all 25 scriptCode bytes

  A prefix invariant retains each copied byte and preserves every
  address outside the destination, including the original script.
  The register counter determines the loop exit.

  Checked claims:
  * The linked byte loop reaches +504 after 25 actual stores.
  * Each byte of the inline vector matches its input byte.
-/

namespace BtcLean.Impl.ISA.X86.Eval.CheckSig

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m heap : Memory} {f : Flags} {r : Nat → Word}
  {base sp fs data array checker err slot guard : Word} {s t : State}

open Scan (Framed)

private theorem previous (m : Memory) (slot value : Word) {i n : Nat}
    (earlier : i < n) (fit : n < 25) :
    storeLE 1 m (slot + word n) value (slot + word i) = m (slot + word i) := by
  have apart : DisjointRead (slot + word n) 1 (slot + word i) 1 := by
    apply DisjointRead.atOffsets
    intro j
    simp only [word, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have off := apart 0 (by decide)
  simp only [BitVec.add_zero] at off
  exact ite_eq_right (not_lt.mpr off)

/-- Each prefix of the byte loop is reached with the source still
intact and exactly the indicated leading bytes copied. -/
theorem copyBytes {n : Nat} (bound : n ≤ 25)
    (code : Mapped base coreAMD64EvalCheckSig s.mem)
    (ex : UserSpan p.executable base coreAMD64EvalCheckSig.size)
    (pc : s.pc = base + 488) (src : s.regs 6 = data) (dest : s.regs 0 = slot)
    (zero : s.regs 2 = 0) (count : s.regs 7 = 25)
    (read : UserSpan p.readable data 25) (write : UserSpan p.writable slot 25)
    (apart : DisjointRead slot 25 data 25) :
    ∃ t, CheckedTrace p s t ∧ t.pc = base + (if n = 25 then 504 else 488) ∧
      t.fsBase = s.fsBase ∧ t.regs 4 = s.regs 4 ∧ t.regs 5 = s.regs 5 ∧
      t.regs 12 = s.regs 12 ∧ t.regs 13 = s.regs 13 ∧ t.regs 14 = s.regs 14 ∧
      t.regs 15 = s.regs 15 ∧ t.regs 3 = s.regs 3 ∧ t.regs 6 = data ∧
      t.regs 0 = slot ∧ t.regs 2 = word n ∧ t.regs 7 = 25 ∧
      Framed s.mem t.mem slot 25 ∧
      ∀ i, i < n → t.mem (slot + word i) = s.mem (data + word i) := by
  induction n with
  | zero =>
    exact ⟨s, .refl, pc, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, src, dest,
      zero, count, fun _ _ _ => rfl, fun _ h => by omega⟩
  | succ n ih =>
    obtain ⟨u, path, site, tls, top, bp, a, b, c, d, legacy, fromSrc, toDest,
      index, length, frame, prefixBytes⟩ := ih (by omega)
    rw [ite_eq_right (by omega)] at site
    have loaded := frame.mapped (Payload.textAway write ex) code
    obtain ⟨_, t, step, next, fs, mem, stack, basePtr, a', b', c', d', version,
      source, dst, newIndex, size⟩ := copyByte (fs := u.fsBase) (f := u.flags)
      (i := n) bound loaded ex fromSrc toDest index length read write
    rw [← site] at step
    refine ⟨t, path.trans step, next, fs.trans tls, stack.trans top, basePtr.trans bp,
      a'.trans a, b'.trans b, c'.trans c, d'.trans d, version.trans legacy,
      source, dst, newIndex, size, ?_, ?_⟩
    · rw [mem]
      exact Framed.write (by simp [word, BitVec.toNat_ofNat]; omega) frame
    intro i hi
    rw [mem]
    by_cases h : i = n
    · subst i
      rw [Btcd.RiscV.readByte, frame.byte apart bound]
      simp [storeLE, BitVec.truncate, BitVec.zeroExtend]
    rw [previous _ _ _ (by omega) bound, prefixBytes i (by omega)]

end BtcLean.Impl.ISA.X86.Eval.CheckSig
