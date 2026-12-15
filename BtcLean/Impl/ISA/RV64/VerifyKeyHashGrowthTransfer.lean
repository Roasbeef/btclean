import BtcLean.Impl.ISA.RV64.VerifyKeyHashGrowthMemcpy

/-!
  # The resolved RV64 signature header copy

  The pool has a separate copy entry for the inline header. Its
  arguments include the new buffer and a one to three byte count.

  Checked claims:
  * The concrete response copies every byte and preserves all other reads.
  * The reached service responds at the exact link and destination.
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
open VerifySequencePool (respond move)

variable {cap : Nat}

/-- The memcpy response uses the original source snapshot and
leaves every disjoint read unchanged. -/
theorem movePrefix (call : State) (count : call.regs 12 = word width) (bound : width < 2 ^ 64) :
    Core.Copy.Prefix call.mem (move call).mem (call.regs 11) (call.regs 10) width width := by
  have bytes : (call.regs 12).toNat = width := by
    rw [count, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  constructor
  · intro a n gap
    induction n with
    | zero => rfl
    | succ n ih =>
      have same : (move call).mem (a + BitVec.ofNat 64 n) = call.mem (a + BitVec.ofNat 64 n) := by
        simp only [move, bytes, ite_eq_right (Nat.not_lt.mpr (gap n (by omega)))]
      rw [readLE, ih (fun j hj => gap j (by omega)), same]
      rfl
  intro i hi
  simp only [move, BitVec.add_comm (call.regs 10), BitVec.add_sub_cancel, bytes]
  have size : (word i).toNat = i := by rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [size, ite_eq_left hi]

/-- The signature builder copies the complete short header. -/
theorem copyRegion (call : State) (count : call.regs 12 = word width) (few : width ≤ 3) :
    Core.Copy.Prefix call.mem (move call).mem (call.regs 11) (call.regs 10) width width :=
  movePrefix call count (by omega)

/-- A copy on the resolved header site has a real link, aligned frame,
disjoint accessible ranges and a response preserving all reads outside the copy. -/
def HeaderTransfer (width : Nat) (s t : State) : Prop :=
  ∃ call, CheckedTrace permissions s call ∧ call.pc = 0x5700 ∧
    call.regs 1 = coreRV64PrevectorChangeBase + 134 ∧ call.regs 2 = insertFrame ∧
    insertFrame.toNat % 16 = 0 ∧ call.regs 10 = signatureBuffer ∧
    call.regs 11 = pushObject ∧ call.regs 12 = word width ∧ 1 ≤ width ∧ width ≤ 3 ∧
    Span permissions.readable pushObject width ∧ Span permissions.writable signatureBuffer width ∧
    DisjointRead signatureBuffer width pushObject width ∧
    respond call = some t ∧ t.regs = call.regs ∧
    Core.Copy.Prefix s.mem t.mem pushObject signatureBuffer width width

/-- A bounded request at the linked header site gives the concrete
copy response on the supplied destination. -/
theorem memcpyReply (pc : s.pc = 0x5700)
    (link : s.regs 1 = coreRV64PrevectorChangeBase + 134) (dst : s.regs 10 = signatureBuffer)
    (arg : s.regs 12 = word width) (one : 1 ≤ width) (few : width ≤ 3) :
    respond s = some (move s) := by
  have count : (s.regs 12).toNat = width := by
    rw [arg, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [respond, pc, count, link, dst, ite_eq_right (by decide),
    ite_eq_right (fun h => (by decide : (0x5700 : Word) ≠ VerifyWitness.fill) h.1),
    ite_eq_right (by decide), ite_eq_right (by decide),
    ite_eq_right (fun h => (by decide : (0x5700 : Word) ≠ 0x5500) h.1),
    ite_eq_left ⟨rfl, rfl, rfl, one, few⟩]

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
