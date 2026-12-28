import BtcLean.Impl.ISA.RV64.Chain.HeaderTable.TableAt
import BtcLean.Impl.ISA.RV64.Chain.MostWork.ChainPlace
import BtcLean.Impl.ISA.RV64.Chain.Since
import BtcLean.Impl.ISA.RV64.Chain.StringAt

/-!
  # The frame of `InvalidChainFound` of Core on RV64

  The function has a frame of 336 bytes, and the functions that it calls use up to 16 KiB
  below it. The saved registers and the guard are at the top of the frame. The messages write
  only below them.

  Checked claims:
  * `FoundSaved.copied`: the saved registers stay with the bytes that have them.
  * `FoundSaved.since`: a step that changes only the stack below the saved registers keeps them.
  * `Since.within`: a later step in parts of a range adds no range.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open CoreSpend (Data)
open Wide

variable {p : Permissions} {H : Heap (Data p)} {K : ChainPlace} {cell : Word} {r u : Nat → Word}
  {m mid heap : Memory} {c : Nat}

/-- The return address, the saved registers and a copy of the guard at `cell` are on the
stack. -/
abbrev FoundSaved (cell : Word) (r : Nat → Word) (m heap : Memory) : Prop :=
  readLE heap (r 2 - 8#64) 8 = r 1 ∧ readLE heap (r 2 - 16#64) 8 = r 8 ∧
    readLE heap (r 2 - 24#64) 8 = r 9 ∧ readLE heap (r 2 - 32#64) 8 = r 18 ∧
      readLE heap (r 2 - 40#64) 8 = r 19 ∧ readLE heap (r 2 - 48#64) 8 = r 20 ∧
        readLE heap (r 2 - 56#64) 8 = r 21 ∧ readLE heap (r 2 - 64#64) 8 = r 22 ∧
          readLE heap (r 2 - 72#64) 8 = r 23 ∧ readLE heap (r 2 - 80#64) 8 = r 24 ∧
            readLE heap (r 2 - 104#64) 8 = readLE m cell 8

/-- The stack below the saved registers. -/
abbrev foundScratch (r : Nat → Word) : Word × Nat := (r 2 - 16720#64, 16616)

/-- The stack pointer, the `Chainstate`, the place of the guard and the registers that the
function does not use. -/
abbrev FoundHeld (cell : Word) (K : ChainPlace) (r u : Nat → Word) : Prop :=
  u 2 = r 2 - 336#64 ∧ u 8 = K.state ∧ u 19 = cell ∧ Keeps [3, 4, 25, 26, 27] u r

/-- A step that keeps the 104 bytes below the old stack pointer keeps them. -/
theorem FoundSaved.copied (h : FoundSaved cell r m mid)
    (copy : Copy mid heap (r 2 - 104#64) (r 2 - 104#64) 104) : FoundSaved cell r m heap := by
  have slot (k o : Nat) (sum : k + o = 104) (fit : o + 8 ≤ 104) :
      readLE heap (r 2 - BitVec.ofNat 64 k) 8 = readLE mid (r 2 - BitVec.ofNat 64 k) 8 := by
    have place : r 2 - BitVec.ofNat 64 k = r 2 - 104#64 + BitVec.ofNat 64 o := by
      have : (104#64 : Word) = BitVec.ofNat 64 k + BitVec.ofNat 64 o := by
        rw [← BitVec.ofNat_add, sum]
      bv_omega
    rw [place]
    exact read_copied (copy_slice (o := o) (k := 8) copy fit)
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11⟩ := h
  exact ⟨(slot 8 96 rfl (by decide)).trans s1, (slot 16 88 rfl (by decide)).trans s2,
    (slot 24 80 rfl (by decide)).trans s3, (slot 32 72 rfl (by decide)).trans s4,
    (slot 40 64 rfl (by decide)).trans s5, (slot 48 56 rfl (by decide)).trans s6,
    (slot 56 48 rfl (by decide)).trans s7, (slot 64 40 rfl (by decide)).trans s8,
    (slot 72 32 rfl (by decide)).trans s9, (slot 80 24 rfl (by decide)).trans s10,
    (slot 104 0 rfl (by decide)).trans s11⟩

/-- A step that changes only the stack below the saved registers keeps them. -/
theorem FoundSaved.since (h : FoundSaved cell r m mid)
    (step : Since H [] [foundScratch r] c mid heap)
    (used : H.Owned mid (r 2 - 16720#64) 16720) : FoundSaved cell r m heap :=
  h.copied (step.copy (used_part used (by region : Part (r 2 - 104#64, 104)
    (r 2 - 16720#64, 16720))) (List.forall_mem_singleton.mpr (by region)))

/-- A later step in parts of the one range of the first step. -/
theorem Since.within {a : Word × Nat} {S : List (Word × Nat)} {d : Nat} {later : Memory}
    (h : Since H [] [a] c m mid) (k : Since H [] S d mid later) (inside : ∀ q ∈ S, Part q a) :
    Since H [] [a] (c + d) m later :=
  h.trans k (by simp) fun q mem => .inl ⟨_, .head _, inside q mem⟩

end BtcLean.Impl.ISA.RV64.Chain
