import BtcLean.Impl.ISA.X86.InterpreterTwoRotMoveCode

/-!
  # The loop of OP_2ROT on x86-64

  Checked claims:
  * `twoRotErase`: the loop removes the two lowest of six elements and
    releases their blocks. The vectors in the frame stay as they are.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base init : Memory} {fs old out : Word} {E : EvalCall} {mine : List (Word × Nat)}
  {k n room cap i : Nat} {last : List UInt8} {mid front : List StackRow} {vs : List Spare}
  {g : Nat → Word} {u : State} {post : State → Prop} {a b c d e x : StackRow}

/-- One step of the loop and the test after it. -/
private theorem twoRotLoop (fixed : EvalFixed p H lib S base init fs E)
    (h : Loaded H S base init E mine k u.mem n old room last out cap (front ++ mid) vs [])
    (size : mid.length = 6) (more : i < 3)
    (site : Reached fs E.sp (twoRotRegs g E.vec out front.length i) 21275 u.mem u)
    (z0 : u.regs 16 = 0#64) (z1 : u.regs 17 = 0#64) (df : u.directionFlag = false)
    (next : ∀ v, Loaded H S base init E mine k v.mem n old room last out cap
        (front ++ (mid.set i (mid[i + 2]'(by omega))).set (i + 2) noRow) vs [] →
      Reached fs E.sp (twoRotRegs g E.vec out front.length (i + 1)) 21275 v.mem v →
      v.regs 16 = 0#64 → v.regs 17 = 0#64 → v.directionFlag = false → Served p lib post v) :
    Served p lib post u := by
  refine h.move twoRotMove twoRotBack (by decide) fixed (i := front.length + i) two_pos
    (by simp only [List.length_append, size]; omega) site
    (by simp [twoRotRegs, put_apply]) z0 z1 df fun v h site z0 z1 df => ?_
  rw [move_append (by omega)] at h
  have body := h.stage.body fixed
  simp only [List.length_append, List.length_set, size] at body
  obtain ⟨pc, r, f, m, fsU⟩ := v
  obtain ⟨pcE, tls, top, kept, -⟩ := site
  dsimp only at *
  subst pcE tls
  obtain ⟨-, x, path, siteX, z0, z1⟩ := twoRotNext (f := f) (fs := fsU) body top kept more z0 z1
  exact .code path (next x (siteX.mem.symm ▸ h) ⟨siteX.pc, siteX.tls, siteX.top, siteX.kept, rfl⟩
    z0 z1 (path.direction.trans df))

/-- The code removes the fifth and the sixth element from the top. -/
theorem twoRotErase (fixed : EvalFixed p H lib S base init fs E)
    (h : Loaded H S base init E mine k u.mem n old room last out cap
      (front ++ [a, b, c, d, e, x]) vs [])
    (site : EvalSite fs E (evalEntry + BitVec.ofNat 64 21261) u) (a0 : u.regs 0 = E.vec)
    (z0 : u.regs 16 = 0#64) (z1 : u.regs 17 = 0#64)
    (next : ∀ v, Loaded H S base init E mine k v.mem n old room last out cap
        (front ++ [c, d, e, x]) vs [] →
      EvalSite fs E (evalEntry + BitVec.ofNat 64 21416) v →
      v.regs 14 = nextPlace out (front ++ [c, d, e, x]) → Served p lib post v) :
    Served p lib post u := by
  have body := h.stage.body fixed
  simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add,
    Nat.reduceAdd] at body
  obtain ⟨pc, r, f, m, fsU⟩ := u
  obtain ⟨pcE, top, frame, script, tls, df⟩ := site
  dsimp only at *
  subst pcE tls
  obtain ⟨-, v, path, siteV, z0, z1⟩ := twoRotEnter (f := f) (fs := fsU) body top a0 z0 z1
  refine .code path ?_
  have dfV := path.direction.trans df
  rw [← siteV.mem] at h
  replace siteV : Reached fsU E.sp (twoRotRegs r E.vec out front.length 0) 21275 v.mem v :=
    { siteV with mem := rfl }
  refine twoRotLoop fixed h rfl (by decide) siteV z0 z1 dfV fun v h site z0 z1 df => ?_
  refine twoRotLoop fixed h rfl (by decide) site z0 z1 df fun v h site z0 z1 df => ?_
  refine twoRotLoop fixed h rfl (by decide) site z0 z1 df fun v h site z0 z1 df => ?_
  refine h.move twoRotMove twoRotBack (by decide) fixed (i := front.length + 3) two_pos (by simp)
    site (by simp [twoRotRegs, put_apply]) z0 z1 df fun v h site _ _ dfL => ?_
  rw [move_append (by simp)] at h
  replace h : Loaded H S base init E mine k v.mem n old room last out cap
      ((front ++ [c, d, e, x]) ++ List.replicate 2 noRow) vs [] := by
    rw [List.append_assoc]
    exact h
  have body := h.stage.body fixed
  simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add,
    Nat.reduceAdd, List.length_replicate, Nat.add_assoc] at body
  have h0 := (h.stage.headers (i := front.length + 4) (by simp)).1
  have h1 := (h.stage.headers (i := front.length + 5) (by simp)).1
  obtain ⟨pc, r', f', m', fsU⟩ := v
  obtain ⟨pcE, tls, top', kept, -⟩ := site
  dsimp only at *
  subst pcE tls
  have frame' : r' 5 = E.sp + 1840#64 := (kept 5 (by decide)).trans
    ((by simp [twoRotRegs, put_apply] : twoRotRegs r E.vec out front.length 3 5 = r 5).trans frame)
  have script' : r' 12 = E.script := (kept 12 (by decide)).trans
    ((by simp [twoRotRegs, put_apply] : twoRotRegs r E.vec out front.length 3 12 = r 12).trans
      script)
  obtain ⟨-, t, path, pcT, tlsT, topT, t5, t12, t14, memT⟩ := twoRotLeave (f := f') (fs := fsU)
    body top' frame' kept (by simpa [List.getElem_append_right] using h0)
    (by simpa [List.getElem_append_right] using h1)
  refine .code path (next t ?_ ⟨pcT, topT, t5.trans frame', t12.trans script', tlsT,
    path.direction.trans dfL⟩ (by simpa [nextPlace] using t14))
  rw [memT]
  refine h.cut (os := []) fixed two_ne_zero (objectStoreFirst .refl le_rfl) (by simp) (by simp)
    (by simp) ?_
  rw [StackReads.eight]
  simp

end BtcLean.Impl.ISA.X86.Interpreter
