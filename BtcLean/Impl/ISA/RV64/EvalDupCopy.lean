import BtcLean.Impl.ISA.RV64.EvalDupGrowCall
import BtcLean.Impl.ISA.RV64.EvalPayloadSpareCopy

/-!
  # Both RV64 copy paths for OP_DUP

  The one-byte branch loads the stack bounds before its store.
  For a longer payload the library must preserve the stack bounds
  until the interpreter reloads them after the call.

  Checked claims:
  * Both paths copy all bytes into fresh storage before advancing
    the temporary's end.
  * Only a multi-byte copy uses the resolved memmove service.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Dup

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Payload.Spare (Held)

set_option maxRecDepth 65536

variable {p : Permissions} {base sp array slot buf ptr : Word}
  {r regs : Nat → Word} {m : Memory} {n : Nat}

open BtcLean.Impl.ISA.Tokenizer (Keeps)
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.SpendImages

variable {live : Word → Prop} {response : State → Option State}
  {bias fn finish limit : Word} {s t u : State} {bytes : List UInt8}

/-- A returning runtime call preserves every OP_DUP loop register. -/
theorem LoopRegs.resume {live : Word → Prop} {s t : State}
    (h : LoopRegs r s.regs) (back : GetOp.Resumes live s t) : LoopRegs r t.regs := by
  intro j hj
  refine (back.2.1 j ?_).trans (h j hj)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj ⊢
  omega

/-- Only the bulk path needs a library call before the end store. -/
def ViaCopy (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (base fn sp buf ptr : Word) (n : Nat) (s u : State) : Prop :=
  if n = 1 then CheckedTrace p s u
  else Memmove.Via p live response fn (base + 4718) sp buf ptr n s u

private theorem inlineKeeps (fresh : Heap.Fresh live p.readable p.writable 0 0 ptr n)
    (copy : Core.Copy.Prefix m t.mem buf ptr n n) : Keeps live m t.mem := by
  intro a ha
  have h : Span live a 1 := by
    refine ⟨by have := a.isLt; omega, ?_⟩
    intro i hi
    rw [show i = 0 by omega]
    simpa using ha
  simpa using copy.1.byte (fresh.apart h) (i := 0) (by decide)

/-- Both copy branches finish with the original source bytes at the
fresh pointer and the loaded stack bounds at the capacity test. -/
theorem copy (path : CheckedTrace p s t)
    (site : Transfer (bias + coreRV64EvalScriptBase) buf ptr finish limit n r s.mem t)
    (image : Text.Mapped (bias + coreRV64EvalScriptBase) coreRV64EvalScript s.mem)
    (exec : TextAccess p (bias + coreRV64EvalScriptBase) coreRV64EvalScript.size)
    (code : Span live (bias + coreRV64EvalScriptBase) coreRV64EvalScript.size)
    (write : Span p.writable (r 2) 1744) (aligned : (r 2).toNat % 16 = 0)
    (stack : Span p.readable (r 9) 24) (sa : (r 9).toNat % 8 = 0)
    (obj : Span live (r 9) 24)
    (endPtr : readLE s.mem (r 9 + 8) 8 = finish) (capacity : readLE s.mem (r 9 + 16) 8 = limit)
    (pos : 0 < n) (bound : n ≤ 520) (read : Span p.readable buf n)
    (source : Span live buf n) (fresh : Heap.Fresh live p.readable p.writable 0 0 ptr n)
    (lib : 1 < n → Memmove.Resolved p bias fn s.mem ∧ Memmove.Runtime p live fn response) :
    let base := bias + coreRV64EvalScriptBase
    ∃ u v, ViaCopy p live response base fn (r 2) buf ptr n s u ∧
      Keeps live s.mem u.mem ∧ (∀ i, i < n → u.mem (ptr + word i) = s.mem (buf + word i)) ∧
      CheckedTrace p u v ∧ Published base ptr finish limit n r u.mem v := by
  obtain ⟨held, size, branch⟩ := site
  have wa : (r 2).toNat % 8 = 0 := by omega
  by_cases one : n = 1
  · rw [ite_eq_left one] at branch
    obtain ⟨pc, dst, endSlot, cap, bytes⟩ := branch
    obtain ⟨v, tail, pub⟩ :=
      inlineEnd (path.mapped image exec.2) exec write wa held dst size endSlot cap
    rw [← pc] at tail
    exact ⟨t, v, by rw [ViaCopy, ite_eq_left one]; exact path,
      inlineKeeps fresh bytes, bytes.2, tail, pub⟩
  rw [ite_eq_right one] at branch
  obtain ⟨pc, link, dst, src, len, same⟩ := branch
  have target : bias + coreRV64EvalScriptBase + -6191744 = bias + coreRV64MemmovePLTBase := by
    rw [BitVec.add_assoc]; rfl
  rw [target] at pc
  have top := held 2 (by decide)
  have many : 1 < n := by omega
  obtain ⟨loaded, runtime⟩ := lib many
  have even : t.regs 1 &&& ~~~1 = t.regs 1 := by
    rw [link]
    exact Guard.aligned_add exec.1 (by decide)
  obtain ⟨u, via, result⟩ := Memmove.invoke (same.symm ▸ loaded) runtime (top.symm ▸ aligned)
    even len many bound (src.symm ▸ read) (src.symm ▸ source) (dst.symm ▸ fresh.2.1)
    (dst.symm ▸ fresh.1.2.2)
  have eta : (⟨bias + coreRV64MemmovePLTBase, t.regs, t.mem⟩ : State) = t := by rw [← pc]
  rw [eta] at via result
  rw [link, top, src, dst] at via
  obtain ⟨back, val, bytes⟩ := result
  have keep : Keeps live s.mem u.mem := same ▸ back.2.2
  have pc' := back.1.trans link
  rw [src, dst, same] at bytes
  obtain ⟨v, tail, pub⟩ := bulkEnd (keep.mapped code image) exec write wa stack sa
    ((keep.read (obj.field 8 8 (by decide))).trans endPtr)
    ((keep.read (obj.field 16 8 (by decide))).trans capacity)
    (held.resume back) (val.trans dst) ((back.2.1 _ (by decide)).trans size)
  rw [← pc'] at tail
  exact ⟨u, v, by rw [ViaCopy, ite_eq_right one]; exact via.prepend path,
    keep, bytes, tail, pub⟩

end BtcLean.Impl.ISA.RV64.Eval.Dup
