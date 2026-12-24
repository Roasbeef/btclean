import BtcLean.Impl.ISA.X86.CheckSigHashFrame
import BtcLean.Impl.ISA.X86.LegacyHashScan

/-!
  # Entry and return of the digest call in an x86-64 signature check

  Checked claims:
  * The script object of the helper is an operand of SignatureHash,
    whether its bytes are inline or in a heap block.
  * After the return the checker has its registers, its digest and all of
    its storage.
-/

namespace BtcLean.Impl.ISA.X86.CheckSig

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open Eval.WitnessHash (Foreign zone below)

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base m : Memory} {fs sp data script pc back : Word} {mine : List (Word × Nat)}
  {k need cap : Nat} {q : Nat → Word} {u v : State} {hash code : List UInt8}

/-- The script object of the helper is an operand of SignatureHash. -/
theorem hashScript (frame : StackFrame S 61440 224 sp) (work : HeapWork H S base m mine k)
    (own : ∀ r ∈ scriptBlocks data cap, r ∈ mine) (object : Foreign p (hashBody sp) script 32)
    (h : HeapScript m script data cap code) :
    Eval.LegacyAny.Script p (hashBody sp) m script data code := by
  refine ⟨object, h.storage, h.short, ?_, h.bytes⟩
  rcases h.form with ⟨small, rfl, -⟩ | ⟨large, block⟩
  · exact object.head _ (by omega)
  · have mem := own (data, cap) (by rw [scriptBlocks_some large]; exact List.mem_singleton.mpr rfl)
    have usable := (work.usable _ mem).1
    have all : Foreign p (hashBody sp) data cap :=
      foreign_outer frame ⟨usable.1, fun i lt => ⟨(usable.2 i lt).1, (usable.2 i lt).2.1⟩⟩
        (work.away _ mem).symm
    exact all.head _ block.fits

/-- After the return only the digest and free stack have changed. -/
theorem hashBack (frame : StackFrame S 61440 224 sp)
    (call : Calling (sp - 16#64) fs q m pc back u)
    (work : HeapWork H S base u.mem mine (k + need))
    (ret : Eval.WitnessHash.Returned (hashBody sp) (sp + 48#64) hash u v) :
    CallSite (sp - 16#64) fs q back v ∧
      H.Keeps [(sp - 61440#64, 61440), (sp + 48#64, 32)] u.mem v.mem ∧
      HeapWork H S base v.mem mine k := by
  have link := call.link
  have parts : ∀ r ∈ [(sp + 48#64, 32), (hashBody sp + below.1, 4896)], Part r S := by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨frame.slot 48 32 (by decide), hashBlock frame⟩
  refine ⟨⟨ret.pc.trans link, ?_, fun j mem => (ret.kept j mem).trans (call.kept j mem),
    ret.tls.trans call.tls, ret.direction⟩, ?_,
    (work.changes ret.mem fun r mem => ⟨S, List.mem_cons_self, parts r mem⟩).fewer⟩
  · rw [ret.top, call.top, BitVec.sub_add_cancel]
  · refine (Heap.Keeps.changes ret.mem fun r mem =>
      work.owned ⟨S, List.mem_cons_self, parts r mem⟩).parts ?_
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    refine ⟨⟨(sp + 48#64, 32), by simp, .refl⟩, (sp - 61440#64, 61440), by simp, ?_⟩
    have := Part.at_ (s := (sp - 61440#64, 61440)) 56520#64 4896 (by norm_num)
    rwa [show (sp - 61440#64, 61440).1 + 56520#64 = hashBody sp + below.1 by
      rw [hash_add]
      change sp - 61440#64 + 56520#64 = _
      rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
      exact congrArg (sp + ·) (by decide)] at this

end BtcLean.Impl.ISA.X86.CheckSig
