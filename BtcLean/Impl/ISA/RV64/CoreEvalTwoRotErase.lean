import BtcLean.Impl.ISA.RV64.CoreEvalTwoRotMoveCode

/-!
  # The loop of OP_2ROT on RV64, all steps

  Checked claims:
  * `twoRotErase`: the loop removes the two lowest of six elements and
    releases their blocks. The vectors in the frame stay as they are.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put_apply)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (saved)
open CoreSpend

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start : Memory} {cell old out : Word} {E : EvalCall} {mine : List (Word × Nat)}
  {k n room cap i : Nat} {last : List UInt8} {mid front : List StackRow} {vs : List Spare}
  {u : State} {post : State → Prop} {a b c d e x : StackRow}

/-- One step of the loop and the test after it. -/
private theorem twoRotLoop (fixed : EvalFixed p H lib S base start cell E)
    (h : Loaded H S base start E mine k u.mem n old room last out cap (front ++ mid) vs [])
    (size : mid.length = 6) (more : i < 3)
    (site : Reach E 9990 (twoRotRegs out front.length i) u)
    (next : ∀ v, Loaded H S base start E mine k v.mem n old room last out cap
        (front ++ (mid.set i (mid[i + 2]'(by omega))).set (i + 2) noRow) vs [] →
      Reach E 9990 (twoRotRegs out front.length (i + 1)) v → Served p lib post v) :
    Served p lib post u := by
  refine h.move twoRotMove (by decide) fixed (i := front.length + i) two_pos
    (by simp only [List.length_append, size]; omega) site (by simp [twoRotRegs, saved])
    (by simp [twoRotRegs]) fun v h site => ?_
  rw [move_append (by omega)] at h
  have body := h.stage.body fixed
  simp only [List.length_append, List.length_set, size] at body
  obtain ⟨x, path, same, siteX⟩ := twoRotNext body more site
  exact .code path (next x (same.symm ▸ h) siteX)

/-- The code removes the fifth and the sixth element from the top. -/
theorem twoRotErase (fixed : EvalFixed p H lib S base start cell E)
    (h : Loaded H S base start E mine k u.mem n old room last out cap
      (front ++ [a, b, c, d, e, x]) vs [])
    (site : Reach E 9990 (twoRotRegs out front.length 0) u)
    (next : ∀ v, Loaded H S base start E mine k v.mem n old room last out cap
        (front ++ [c, d, e, x]) vs [] →
      Reach E 10094 (atEnd v.mem E.vec ++ [(20, third)]) v → Served p lib post v) :
    Served p lib post u := by
  refine twoRotLoop fixed h rfl (by decide) site fun v h site => ?_
  refine twoRotLoop fixed h rfl (by decide) site fun v h site => ?_
  refine twoRotLoop fixed h rfl (by decide) site fun v h site => ?_
  refine h.move twoRotMove (by decide) fixed (i := front.length + 3) two_pos (by simp)
    site (by simp [twoRotRegs, saved]) (by simp [twoRotRegs]) fun v h site => ?_
  rw [move_append (by simp)] at h
  replace h : Loaded H S base start E mine k v.mem n old room last out cap
      ((front ++ [c, d, e, x]) ++ List.replicate 2 noRow) vs [] := by
    rw [List.append_assoc]
    exact h
  have body := h.stage.body fixed
  simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add,
    Nat.reduceAdd, List.length_replicate, Nat.add_assoc] at body
  have h0 := (h.stage.headers (i := front.length + 4) (by simp)).1
  have h1 := (h.stage.headers (i := front.length + 5) (by simp)).1
  obtain ⟨t, path, memT, siteT⟩ := twoRotLeave body site
    (by simpa [List.getElem_append_right] using h0)
    (by simpa [List.getElem_append_right] using h1)
  refine .code path (next t ?_ siteT)
  rw [memT]
  refine h.cut (os := []) fixed two_ne_zero (objectStoreFirst .refl le_rfl) (by simp) (by simp)
    (by simp) ?_
  rw [X86.StackReads.eight]
  simp

end BtcLean.Impl.ISA.RV64.CoreEval
