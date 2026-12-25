import BtcLean.Impl.ISA.HeapScriptKeeps
import BtcLean.Impl.ISA.HeapWork

/-!
  # A script on the stack across a call

  Checked claims:
  * A script object and its block keep their values when a call misses both.
  * A range below a stack pointer misses every slot above the pointer.
-/

namespace BtcLean.Impl.ISA

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {ready : Word → Prop} {H : Heap ready} {S : Word × Nat} {base m heap : Memory}
  {data : Word} {cap k : Nat} {mine rs : List (Word × Nat)}

/-- A script object on the stack survives calls that miss it and its block. -/
theorem script_keeps {obj : Word} {bytes : List UInt8} (work : HeapWork H S base m mine k)
    (h : HeapScript m obj data cap bytes) (object : Part (obj, 32) S)
    (own : ∀ b ∈ scriptBlocks data cap, b ∈ mine) (keep : H.Keeps rs m heap)
    (gap : ∀ r ∈ rs, Apart r (obj, 32)) (gap2 : ∀ r ∈ rs, ∀ b ∈ scriptBlocks data cap, Apart r b) :
    HeapScript heap obj data cap bytes := by
  have data_ : H.Owned m data bytes.length ∧ Clear rs data bytes.length := by
    rcases h.form with ⟨short, rfl, -, -⟩ | ⟨some, block⟩
    · have part : Part (data, bytes.length) (data, 32) := .head (by omega)
      exact ⟨work.owned (r := (data, bytes.length)) ⟨S, by simp, part.trans object⟩,
        Clear.apart (r := (data, bytes.length)) fun r mem => (gap r mem).mono_right part⟩
    · have part : Part (data, bytes.length) (data, cap) := .head block.fits
      have mem2 : (data, cap) ∈ scriptBlocks data cap := by simp [scriptBlocks_some some]
      exact ⟨work.owned (r := (data, bytes.length)) ⟨(data, cap), by simp [own _ mem2], part⟩,
        Clear.apart (r := (data, bytes.length)) fun r mem =>
          (gap2 r mem _ mem2).mono_right part⟩
  exact h.keeps keep (work.owned (r := (obj, 32)) ⟨S, by simp, object⟩) data_.1
    (Clear.apart (r := (obj, 32)) gap) data_.2

/-- A callee's frame lies below the slots of its caller. -/
theorem apart_under {a b o : Word} {n k : Nat} (at_ : a + BitVec.ofNat 64 k = b)
    (le : k < 2 ^ 63) (fit : o.toNat + n ≤ 2 ^ 63) : Apart (a, k) (b + o, n) := by
  have := Apart.behind (a := a) (n := n) (k := k) (BitVec.ofNat 64 k + o)
    (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  rw [← BitVec.add_assoc, at_] at this
  exact this.symm

end BtcLean.Impl.ISA
