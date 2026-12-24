import BtcLean.Impl.ISA.X86.VerifyUnlockStrictRequest
import BtcLean.Impl.ISA.X86.VerifyUnlockLaxChoice
import BtcLean.Impl.ISA.X86.EvalPubKeyLaxCall

/-!
  # The x86-64 invocation selected by the measured lax payloads

  The final choice tests both the first overflow marker and the
  second measured length. Zero values use the fitting branch.

  Checked claims:
  * Both fitting integers reach the populated call. Either oversize
    integer supplies the exact control state for reset.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64.EngineWitness (separate)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Core.SecpParse
open Core.SequencePool (payload)
open Eval.PubKey
open BtcLean.Secp256k1 (Point natOfBytes groupOrder)

set_option maxRecDepth 65536

variable {hash signature key left right input output : List UInt8} {m : Memory} {x z code : Nat}
  {y k b e w q s t u c out : State} {deep reset : Bool}
  {sig : Nat → Nat → Vector UInt8 64} {encode : Point → Vector UInt8 64}

/-- A fitting pair reaches the populated call with both full fields,
even if the compact parser will reject a scalar's value. -/
theorem LaxChoice.direct [supplied : Core.CallerMemory (BitVec 64)]
    (h : LaxChoice left right b e q t) (entry : AtDerEntry signature y b e)
    (source : Source hash y.mem deep) (size : hash.length = 20)
    (lo : left.length ≤ 32) (hi : right.length ≤ 32) :
    ∃ s, StrictRequest false (compactField left ++ compactField right) b e t s := by
  obtain ⟨_, frame, top, site, flag, data⟩ := h
  have images := (source.afterVerifier (nestedFrame entry.frame frame.frame)).parsers size
  have sites : t.pc = coreAMD64ParseDerLaxBase + 848 ∨
      t.pc = coreAMD64ParseDerLaxBase + 761 := by
    rcases site with pc | ⟨_, pc⟩
    · rw [strictEnd, ite_eq_left hi] at pc
      exact .inl pc
    rw [ite_eq_left lo] at pc
    exact .inr pc
  simp only [strictMarker, writtenDigits, ite_eq_left lo, ite_eq_left hi] at flag data
  obtain ⟨_, s, called, target, thread, mem, sp, ctx, dest, input, _, _, a12, a13, a14, a15⟩ :=
    callMeasured (f := t.flags) (fs := t.fsBase) images.der.1 images.der.2
      top frame.ptr.2 frame.ptr.1 flag sites (writable (by decide) (by decide))
      images.slot.2 images.slot.1
  have step : CheckedTrace permissions t s := called
  have push : Scan.Framed t.mem s.mem (derSP - 8) 8 := by
    rw [mem]
    exact fun _ _ clear => clear.read_store _ _
  have below : Scan.Framed t.mem s.mem 0x27000 784 :=
    fun a n clear => push a n (clear.storeField 712 8 (by decide))
  have live := frame.advance step below (a12.trans frame.ptr.1.symm)
    (a13.trans frame.ptr.2.symm) a14 a15 thread
  have len : (compactField left ++ compactField right).length = 64 := by
    rw [List.length_append, compactField_length lo, compactField_length hi]
  refine ⟨s, StrictRequest.build entry source size step live target sp ?_ ctx dest input len ?_⟩
  · rw [mem, Scan.read_eight]
    rfl
  have free : DisjointRead (derSP - 8) 8 derSP 64 :=
    separate (by decide) (by decide) (by decide)
  exact fun j hj => (push.byte free (hj.trans_eq len)).trans (data j hj)

/-- Every wide pair reaches one of two reset sites. The second
overflow takes precedence, and the other site tests the first marker. -/
theorem LaxChoice.wide (h : LaxChoice left right b e q t)
    (long : ¬(left.length ≤ 32 ∧ right.length ≤ 32)) :
    t.pc = coreAMD64ParseDerLaxBase + 367 ∨
      t.pc = coreAMD64ParseDerLaxBase + 848 ∧ t.regs 1 = 1 := by
  obtain ⟨_, _, _, site, flag, _⟩ := h
  rcases site with site | ⟨empty, pc⟩
  · by_cases fits : right.length ≤ 32
    · rw [strictEnd, ite_eq_left fits] at site
      rw [strictMarker, ite_eq_right (fun k => long ⟨k, fits⟩)] at flag
      exact Or.inr ⟨site, flag⟩
    rw [strictEnd, ite_eq_right fits] at site
    exact Or.inl site
  have width : ¬left.length ≤ 32 := fun k => long ⟨k, by simp [empty]⟩
  rw [ite_eq_right width] at pc
  exact .inl pc

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
