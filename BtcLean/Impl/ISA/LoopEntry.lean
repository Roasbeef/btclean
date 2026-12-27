import BtcLean.Impl.ISA.LoopLower
import BtcLean.Impl.ISA.LoopStretch

/-!
  # The way into btcd's loop and out of it

  Execute and executeLoop have small frames above the stack pointer of the loop.
  This module does not depend on the architecture.

  Checked claims:
  * Stores to these frames keep the state of the loop.
  * For the caller of Execute, the whole run changes only the engine, the cells
    of the opcodes, new heap objects and the unused part of the stack.
-/

namespace BtcLean.Impl.ISA.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {j : Job} {w : Turn} {m heap out : Memory} {cost k : Nat}

/-- What a run of Execute changes for its caller. -/
def outerWords (j : Job) (w : Turn) : List (Word × Nat) :=
  stillWords j.pl.vm ++ cells j.pl w.conds w.room j.ctx.sigVersion

/-- Stores to the stack area keep the state of the loop. -/
theorem Primed.area_kept (h : Primed j w m) (same : ∀ x, w.a.Off x → heap x = m x) :
    Primed j w heap := by
  have keep (off n k : Nat) (mem : (j.pl.vm + word off, n) ∈ stillWords j.pl.vm) (add : Nat)
      (fits : add + k ≤ n) (le : off + n ≤ 440) :
      readLE heap (j.pl.vm + word (off + add)) k = readLE m (j.pl.vm + word (off + add)) k := by
    have := read_part (area_still h.holds same _ mem) (h.holds.engine.read.field off n le).1 fits
    rwa [BitVec.add_assoc, word, word, ← BitVec.ofNat_add] at this
  have tok : (j.pl.vm + word 176, 112) ∈ stillWords j.pl.vm := by simp [stillWords, word]
  have wit : (j.pl.vm + word 384, 32) ∈ stillWords j.pl.vm := by simp [stillWords, word]
  have token (add k : Nat) (fits : add + k ≤ 112) := keep 176 112 k tok add fits (by decide)
  exact {
    frame := area_frame h.frame same
    area := h.area
    holds := h.holds.area h.frame same
    token := ⟨⟨(token 0 8 (by decide)).trans h.token.1.1,
      (token 8 8 (by decide)).trans h.token.1.2.1, (token 16 8 (by decide)).trans h.token.1.2.2.1,
      (token 28 4 (by decide)).trans h.token.1.2.2.2.1,
      (token 72 8 (by decide)).trans h.token.1.2.2.2.2⟩, h.token.2⟩
    position := by
      refine ⟨?_, h.position.2⟩
      rw [show readLE heap (j.pl.vm + 208) 4 = readLE m (j.pl.vm + 208) 4 from
        token 32 4 (by decide)]
      exact h.position.1
    nested := h.nested
    parsed := h.parsed
    parses := h.parses
    reaches := h.reaches
    mode := fun t mem => by
      have one := keep 384 32 8 wit 8 (by decide) (by decide)
      have two := keep 384 32 8 wit 0 (by decide) (by decide)
      have mode := h.mode t mem
      revert mode
      cases j.ctx.sigVersion
      · exact fun ⟨tap, old⟩ => ⟨tap, old.imp_left one.trans⟩
      · exact fun ⟨tap, set, old⟩ => ⟨tap, fun no => set (one.symm.trans no), two.trans old⟩
      · exact fun ⟨tap, set, old⟩ => ⟨tap, fun no => set (one.symm.trans no), two.trans old⟩
    extra := j.steady _ _ _ _ h.extra fun x mem => ⟨mem, same x (h.frame.off x mem)⟩
    enough := le_trans h.enough (area_grown h.frame.held same).room }

/-- The same with the limit of the rule. -/
theorem Ready.area_kept (h : Ready j w m) (same : ∀ x, w.a.Off x → heap x = m x) :
    Ready j w heap :=
  ⟨h.toPrimed.area_kept same, h.small⟩

/-- The changes `rs` as the caller sees them, for ranges `qs` that cover them. The stack pointer of
the caller is `k` bytes higher, and the stores to the frames between the two lie below it. -/
theorem Primed.outer_any {rs qs : List (Word × Nat)} (h : Primed j w m) (top : k < w.a.top)
    (writes : Changes [(w.a.sp, k)] m heap) (s : GoSpent j.H w.a.sp rs cost heap out)
    (rest : ∀ r ∈ rs, r ∈ qs ∨ Inside r (w.a.sp, k)) :
    GoSpent j.H (w.a.sp + word k) qs cost m out := by
  have f := h.frame
  have floor := f.held.deep
  have place : (w.a.sp + word k).toNat = w.a.sp.toNat + k := by
    have span := f.held.write.1
    rw [StackArea.below_nat (by omega)] at span
    rw [BitVec.toNat_add, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := k) (by omega),
      Nat.mod_eq_of_lt (by omega)]
  have same : ∀ x, w.a.Off x → heap x = m x := fun x off => writes x fun r mem => by
    obtain rfl := List.mem_singleton.mp mem
    exact f.held.off_base off top.le
  have grown := area_grown f.held same
  refine ⟨by simpa using grown.trans s.grown, fun x safe away => ?_⟩
  have far : k ≤ (x - w.a.sp).toNat := by
    have := x.isLt
    have := w.a.sp.isLt
    rw [BitVec.toNat_sub]
    rcases safe.high with low | high <;> omega
  refine (s.kept x ((safe.grown grown).deeper (by omega)) fun r mem => ?_).trans
    (writes x fun r mem => ?_)
  · rcases rest r mem with mem | inside
    · exact away r mem
    · exact inside.outside far
  · obtain rfl := List.mem_singleton.mp mem
    exact far

/-- The same for the words that the loop may change. -/
theorem Primed.outer_all {rs : List (Word × Nat)} (h : Primed j w m) (top : k < w.a.top)
    (writes : Changes [(w.a.sp, k)] m heap) (s : GoSpent j.H w.a.sp rs cost heap out)
    (rest : ∀ r ∈ rs, r ∈ outerWords j w ∨ Inside r (w.a.sp, k)) :
    GoSpent j.H (w.a.sp + word k) (outerWords j w) cost m out := h.outer_any top writes s rest

/-- The same for the words that the loop changes. -/
theorem Primed.outer (h : Primed j w m) (low : 16 ≤ k) (top : k < w.a.top)
    (writes : Changes [(w.a.sp, k)] m heap)
    (s : GoSpent j.H w.a.sp (stretchWords j w) cost heap out) :
    GoSpent j.H (w.a.sp + word k) (outerWords j w) cost m out :=
  h.outer_all top writes s fun r mem => by
    rcases List.mem_cons.mp mem with rfl | mem
    · exact .inr ⟨8, rfl, low⟩
    · exact .inl mem

end BtcLean.Impl.ISA.Loop
