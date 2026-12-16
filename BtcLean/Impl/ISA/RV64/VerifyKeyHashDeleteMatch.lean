import BtcLean.Impl.ISA.RV64.VerifyKeyHashDeleteCompare
import BtcLean.Impl.ISA.Spend.KeyHashDeletion

/-!
  # Comparisons at the five locking opcodes and the end

  The signature pattern includes its original hash type. Only a push
  of the 20-byte hash can match at an actual opcode boundary. The
  end cursor has no bytes left.

  Checked claims:
  * The sole possible match starts at offset two and occupies 21 bytes.
  * An in-bounds comparison uses the full inline pattern and original slice.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open VerifySequencePool (permissions)
open VerifySequenceFixture (access imageIndex executable)
open VerifyWitness (away)
open Tokenizer (word)
open Scan (Framed)

set_option maxRecDepth 65536

variable {r q : Nat → Word} {m heap : Memory} {n width : Nat}
  {ptr address array : Word} {hash signature key : List UInt8}
  {s t u v w x y z b : State}

open Core.SequencePool (signatureBuffer)

variable {data : Word} {back out : State} {idx len removed : Nat}
  {kept : List UInt8}

/-- The comparison ends at either the script reader or the only
possible deletion, with the true pattern count in all three registers. -/
def Tested (hash signature : List UInt8) (idx : Nat) (s : State) : Prop :=
  if idx = 2 ∧ signature = hash then
    s.pc = coreRV64FindAndDeleteBase + 370 ∧ s.regs 10 = 21 ∧
      s.regs 16 = 21 ∧ s.regs 17 = 21
  else s.pc = coreRV64FindAndDeleteBase + 282

/-- When the complete signature equals the 20-byte hash its push
covers exactly 21 bytes, including the direct length byte. -/
theorem patternSame (size : hash.length = 20) :
    (Script.pushEncoding hash).length = 21 := by
  rw [Spend.signaturePush_length (by omega : hash.length ≤ 520), size]
  decide

/-- The byte comparison does not disturb the two versions of the
remaining length or the script and output cursors. -/
theorem Remaining.bytes {a : Nat → Word} (h : Remaining r q idx len removed)
    (keep : ∀ j, j ∉ [12, 13, 14, 15] → a j = q j) :
    Remaining r a idx len removed := by
  refine ⟨h.1.keep ?_, (keep 9 (by decide)).trans h.2.1, (keep 18 (by decide)).trans h.2.2⟩
  intro j hj
  apply keep
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj ⊢
  omega

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- Every in-bounds candidate compares the actual inline signature
push to the corresponding equally sized part of the locking script. -/
theorem AtBytes.test
    (regs : AtBytes r idx len removed (Script.pushEncoding signature).length s)
    (inputs : DeleteInputs hash signature data s.mem)
    (size : hash.length = 20) (bound : signature.length ≤ 520)
    (cursor : idx ∈ [0, 1, 2, 23, 24])
    (fit : idx + (Script.pushEncoding signature).length ≤ 25) :
    CheckedArrives permissions s (fun t =>
      Tested hash signature idx t ∧ Remaining r t.regs idx len removed ∧ t.mem = s.mem) := by
  obtain ⟨pc, remain, bytes, limit, src, pat, phy, low, _⟩ := regs
  obtain ⟨pos, _, _, base, _⟩ := inputs.size
  rw [patternData, ite_eq_left (by omega)] at base
  have first : Core.ScriptRange s.mem (s.regs 15) (s.regs 11)
      (Script.pushEncoding signature) := by
    rw [pat, limit, ← base]
    exact inputs.push
  have second := inputs.slice size fit
  rw [← src] at second
  have top : (s.regs 11).toNat ≤ 0x1000000 := by
    rw [limit, BitVec.toNat_add, show pushObject.toNat = 30152 from rfl,
      word, BitVec.toNat_ofNat]
    omega
  obtain ⟨t, path, finish, mem, keep⟩ := compareBytes
    (inputs.image.mapped size (imageIndex coreRV64FindAndDeleteBase) rfl (by decide +kernel))
    (executable .findAndDelete (by decide +kernel)) first second top
    (by rw [lockAt_toNat fit]; omega) (lockSlice_length size fit).symm
    (List.ne_nil_of_length_pos pos)
  rw [← pc] at path
  refine ⟨t, path, ?_, remain.bytes keep, mem⟩
  have matchAt : Script.pushEncoding signature =
      lockSlice hash idx (Script.pushEncoding signature).length ↔ idx = 2 ∧ signature = hash := by
    rw [eq_comm]
    exact Spend.keyHashCursor_take size bound cursor
  simp only [matchAt] at finish
  unfold Tested
  split
  · next eq =>
      have count : word (Script.pushEncoding signature).length = 21 := by
        rw [eq.2, patternSame size]
        rfl
      rw [ite_eq_left eq] at finish
      exact ⟨finish, (keep 10 (by decide)).trans (bytes.trans count),
        (keep 16 (by decide)).trans (phy.trans count),
        (keep 17 (by decide)).trans (low.trans count)⟩
  next ne =>
    rw [ite_eq_right ne] at finish
    exact finish

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
