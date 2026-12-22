import BtcLean.Impl.ISA.RV64.VerifyCopyDispatch
import BtcLean.Impl.ISA.RV64.MemmoveRuntime

/-!
  # The RV64 memmove return in the saved stack loop

  The bulk call returns its destination in a0. The verifier moves that
  pointer to a5 before rejoining the one-byte path at offset 820.

  Checked claims:
  * The return preserves both slots, the witness and the element size.
  * The resolved copy preserves every disjoint read and copies all source bytes.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {p : Permissions} {r regs : Nat → Word} {m : Memory}
  {base bias sp guard buf dst fn : Word} {n : Nat} {s t u : State}
  {response : State → Option State}

open BtcLean.Impl.ISA.SpendImages

/-- The library may write the destination and must preserve all other bytes. -/
def copyKeep (dst : Word) (n : Nat) (a : Word) : Prop :=
  n ≤ (a - dst).toNat

/-- Preserving every byte outside a destination preserves each disjoint read. -/
theorem copyKeep_frame {out : Memory} (keep : Tokenizer.Keeps (copyKeep dst n) m out) :
    Framed m out dst n := by
  intro addr width away
  induction width with
  | zero => rfl
  | succ k ih =>
    rw [readLE, ih (fun j hj => away j (by omega)), keep _ (away k (by omega))]
    rfl

/-- The saved loop variables all occupy callee-saved registers. -/
theorem CopyCursors.after {live : Word → Prop} (h : CopyCursors r regs s.regs sp guard n)
    (back : GetOp.Resumes live s t) : CopyCursors r regs t.regs sp guard n := by
  simp (disch := decide) only [CopyCursors, Live, back.2.1]
  exact h

/-- The first instruction after memmove forwards its result to the
same register used for the inline byte copy. -/
theorem resumeCopy (mapped : Text.Mapped base verdictCode m)
    (held : CopyCursors r regs s.regs sp guard n)
    (pc : s.pc = base + 818) (same : s.mem = m) (dst : s.regs 10 = regs 10)
    (ex : TextAccess p base verdictCode.size) :
    CheckedArrives p s (fun t =>
      t.pc = base + 820 ∧ t.mem = m ∧ t.regs 15 = regs 10 ∧
        CopyCursors r regs t.regs sp guard n) := by
  obtain ⟨addr, rs, heap⟩ := s
  dsimp only at held pc same dst
  subst addr heap
  rv_block mapped 820
  refine ⟨_, .refl, rfl, rfl, dst, ?_⟩
  simpa (config := { decide := true }) only [CopyCursors, Live, put_apply, ↓reduceIte] using held

/-- With the PLT entry resolved, the verifier calls memmove once
with the reloaded length. The response supplies the original bytes
and keeps every disjoint read intact. -/
theorem moveCopy (loaded : Memmove.Resolved p bias fn s.mem)
    (runtime : Memmove.Runtime p (copyKeep dst n) fn response)
    (pc : s.pc = bias + coreRV64VerifyScriptBase + -6212034)
    (link : s.regs 1 = bias + coreRV64VerifyScriptBase + 818)
    (even : (bias + coreRV64VerifyScriptBase).toNat % 2 = 0)
    (top : s.regs 2 = sp) (aligned : sp.toNat % 16 = 0)
    (dest : s.regs 10 = dst) (source : s.regs 11 = buf) (len : s.regs 12 = word n)
    (bulk : 1 < n) (bound : n ≤ 520)
    (read : Span p.readable buf n) (write : Span p.writable dst n)
    (apart : DisjointRead dst n buf n) :
    ∃ t, Memmove.Via p (copyKeep dst n) response fn
        (bias + coreRV64VerifyScriptBase + 818) sp buf dst n s t ∧
      GetOp.Resumes (copyKeep dst n) s t ∧ t.regs 10 = dst ∧
      Copy.Prefix s.mem t.mem buf dst n n := by
  have atStub : s.pc = bias + coreRV64MemmovePLTBase := by
    rw [pc, BitVec.add_assoc]
    rfl
  have restore : (⟨bias + coreRV64MemmovePLTBase, s.regs, s.mem⟩ : State) = s := by
    rw [← atStub]
  have valid : s.regs 1 &&& ~~~1 = s.regs 1 := by
    rw [link]
    exact Guard.aligned_add even (by decide)
  have keep : Span (copyKeep dst n) buf n := ⟨read.1, apart⟩
  have free : Span (fun a => ¬copyKeep dst n a) dst n := by
    refine ⟨write.1, fun i hi => ?_⟩
    change ¬n ≤ (dst + BitVec.ofNat 64 i - dst).toNat
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]
    omega
  obtain ⟨t, via, moved⟩ := Memmove.invoke loaded runtime (top.symm ▸ aligned) valid len
    bulk bound (source.symm ▸ read) (source.symm ▸ keep) (dest.symm ▸ write) (dest.symm ▸ free)
  rw [restore] at via moved
  rw [link, top, source, dest] at via
  obtain ⟨back, ptr, bytes⟩ := moved
  rw [source, dest] at bytes
  exact ⟨t, via, back, ptr.trans dest, copyKeep_frame back.2.2, bytes⟩

end BtcLean.Impl.ISA.RV64.Verify
