import BtcLean.Impl.ISA.X86.EvalRowWriterLength

/-!
  # Empty and nonempty locking scripts

  After the length call, the linked helper rereads the size and
  branches on the unbiased value. Only the nonempty case reloads the
  pointer and calls the SHA writer.

  Checked claims:
  * An empty script reaches the guard check without a SHA call.
  * A nonempty script passes the original payload pointer and byte count.
-/

namespace BtcLean.Impl.ISA.X86.Eval.RowWriter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {f : Flags} {r : Nat → Word}
  {base sp fs : Word} {s t : State}

/-- The second length read skips the payload call for zero bytes.
Every other length reaches the SHA writer with the actual stored pointer. -/
theorem payload {n : Nat} (code : Mapped base coreAMD64OutputWriter m)
    (ex : UserSpan p.executable base coreAMD64OutputWriter.size)
    (top : r 4 = sp) (size : readLE m (r 3 + 28) 4 = word (n + 29))
    (bound : n ≤ 2 ^ 20) (read : UserSpan p.readable (r 3 + 28) 4)
    (ptr : UserSpan p.readable (r 3) 8) (link : UserSpan p.writable (sp - 8) 8)
    (user : (base + 107968).toNat < 2 ^ 47) :
    CheckedArrives p ⟨base + 66, r, f, m, fs⟩ (fun t =>
      if n = 0 then
        t.pc = base + 78 ∧ t.mem = m ∧ t.fsBase = fs ∧
        t.regs 4 = sp ∧ t.regs 12 = r 12 ∧ t.regs 13 = r 13 ∧
        t.regs 14 = r 14 ∧ t.regs 15 = r 15 ∧ t.regs 3 = r 3 ∧ t.regs 5 = r 5
      else AtCall m sp fs r (base + 107968) (base + 122) (readLE m (r 3) 8) (word n) t) := by
  obtain ⟨big, undo⟩ := externalSize bound
  x86_block code
  simp only [zeroAdd, size, GetOp.low (show n + 29 < 2 ^ 32 by omega)]
  refine ⟨read, ?_⟩
  erw [ite_eq_left big]
  x86_block code
  have empty : (word (n + 29) == ((29 : Word).truncate 32).zeroExtend 64) = true ↔
      n = 0 := by
    rw [beq_iff_eq, ← BitVec.toNat_inj, word, BitVec.toNat_ofNat,
      show (((29 : Word).truncate 32).zeroExtend 64).toNat = 29 from rfl]
    omega
  simp only [undo, GetOp.low (show n < 2 ^ 32 by omega),
    GetOp.low (show n + 29 < 2 ^ 32 by omega), empty]
  split_ifs
  · exact ⟨(ex.2 78 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, top,
      rfl, rfl, rfl, rfl, rfl, rfl⟩
  x86_block code
  simp only [top, zeroAdd, addZero, GetOp.low (show n < 2 ^ 32 by omega)]
  exact ⟨ptr, link, user, _, .refl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The payload return reaches the same guard check as the empty path. -/
theorem resume (code : Mapped base coreAMD64OutputWriter m)
    (ex : UserSpan p.executable base coreAMD64OutputWriter.size) :
    CheckedTrace p ⟨base + 122, r, f, m, fs⟩ ⟨base + 78, r, f, m, fs⟩ := by
  suffices CheckedArrives p ⟨base + 122, r, f, m, fs⟩ (· = ⟨base + 78, r, f, m, fs⟩) by
    obtain ⟨_, _, path, rfl⟩ := this
    exact path
  x86_block code
  exact ⟨(ex.2 78 (by decide +kernel)).1, _, .refl, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.RowWriter
