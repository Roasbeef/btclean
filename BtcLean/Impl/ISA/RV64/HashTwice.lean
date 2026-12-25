import BtcLean.Impl.ISA.GoNest
import BtcLean.Impl.ISA.GoSpentFrame
import BtcLean.Impl.ISA.RV64.HashRoutine
import BtcLean.Impl.ISA.RV64.HashTwiceCode

/-!
  # chainhash.DoubleHashH on RV64

  The function calls Sum256 on its argument and again on the digest. Both calls
  leave their result in the argument slots of the frame.

  Checked claims:
  * If Sum256 is a hash routine for SHA-256, then the function is one for double
    SHA-256. It needs 128 more bytes of stack.
-/

namespace BtcLean.Impl.ISA.RV64.Digest

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {lib : Library} {H : GoHeap} {I : Word → Prop} {start m heap : Memory}
  {depth fee cost : Nat} {f g : Word}

/-- The ranges of the frame and of the result. -/
private abbrev twiceRanges (f : Word) : List (Word × Nat) :=
  [(f + word 0, 128), (f + word 136, 56)]

/-- The frame of the function survives its own steps. -/
private theorem twice_frame (fr : GoFrame p H ⟨f, depth, 192⟩ g I start m)
    (s : GoSpent H f (twiceRanges f) cost m heap) : GoFrame p H ⟨f, depth, 192⟩ g I start heap := by
  refine s.frame fr fun x mem r one => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at one
  rcases one with rfl | rfl <;> exact fr.held.off_high (fr.off x mem) (by dsimp only; omega)

/-- The writes of the function are steps of this kind. -/
private theorem twice_spent (fr : GoFrame p H ⟨f, depth, 192⟩ g I start m)
    (h : Changes (twiceRanges f) m heap) : GoSpent H f (twiceRanges f) 0 m heap := by
  refine .plain (fun x mine => h x fun r one => ?_) fun x _ off => h x off
  simp only [List.mem_cons, List.not_mem_nil, or_false] at one
  rcases one with rfl | rfl <;>
    exact fr.held.off_high (fr.held.records x mine) (by dsimp only; omega)

/-- A call changes only the argument slots of the frame. -/
private theorem twice_call (s : GoSpent H f [(f + word 8, 56)] cost m heap) :
    GoSpent H f (twiceRanges f) cost m heap := by
  refine s.mono fun r one => ?_
  obtain rfl := List.mem_singleton.mp one
  exact ⟨_, .head _, 8, by simp [word], by dsimp only; omega⟩

/-- The saved link lies outside the ranges of a call. -/
private theorem twice_link (fr : GoFrame p H ⟨f, depth, 192⟩ g I start m)
    (s : GoSpent H f [(f + word 8, 56)] cost m heap) : readLE heap f 8 = readLE m f 8 := by
  have safe : Span (H.Safe f m) (f + word 0) 8 := fr.slot (by dsimp only; omega)
  have far : DisjointRead (f + word 8) 56 (f + word 0) 8 :=
    frame_apart (size := 192) (fr.held.base fr.held.write).1 (by decide) (by decide) (by decide)
  rw [show f + word 0 = f from BitVec.add_zero _] at safe far
  refine s.read safe fun r one => ?_
  obtain rfl := List.mem_singleton.mp one
  exact far

/-- The copy of the first digest is a slice for the second call. -/
private theorem twice_copy (fr : GoFrame p H ⟨f, depth, 192⟩ g I start m) :
    Source p H ⟨f, depth, 64⟩ m (f + word 64) 32 := by
  have inner := fr.nest 64 32 (k := 0) (d := depth) (top := 64) (by simp) (by decide)
    (by dsimp only; omega) (by decide)
  have near : Span (fun x => I x ∨ Near (f + word 64) 32 x) (f + word 64) 32 :=
    (Near.span (fr.held.high fr.held.read (off := 64) (n := 32) (by dsimp only; omega))).mono
      fun _ => .inr
  rw [show (⟨f, depth, 192⟩ : StackArea).sp - word 0 = f from BitVec.sub_zero _] at inner
  exact .input inner (fr.held.high fr.held.read (by dsimp only; omega)) near

/-- The way from the return of the first call to the return of the function. -/
private theorem twice_rest {link : Word} {first : Memory} {out : State → Prop} {one : List UInt8}
    (sum : HashRoutine p lib H I start btcdRV64Sha256TrampolineBase 32 depth fee Sha256.sha256)
    (text : Linked p I start (btcdRV64DoubleHashHBase, btcdRV64DoubleHashH)) {r : Nat → Word}
    (stack : r 2 = f) (thread : r 27 = g) (fr : GoFrame p H ⟨f, depth, 192⟩ g I start m)
    (home : readLE m f 8 = link) (even : link &&& ~~~1 = link) (long : one.length = 32)
    (digest : ∀ i < 32, m (f + word 8 + word i) = (one.getD i 0).toBitVec)
    (s : GoSpent H f (twiceRanges f) cost first m) (room : fee ≤ H.room m)
    (k : ∀ t : State, t.pc = link → t.regs 2 = f + word 128 → t.regs 27 = g →
      (∀ i < 32, t.mem (f + word 136 + word i) = ((Sha256.sha256 one).getD i 0).toBitVec) →
      GoSpent H f (twiceRanges f) (cost + fee) first t.mem → Served p lib out t) :
    Served p lib out ⟨btcdRV64DoubleHashHBase + word 88, r, m⟩ := by
  have write := fr.held.base fr.held.write
  have read := fr.held.base fr.held.read
  refine .block (twice_again text.1 (text.now fr) stack read write)
    fun ⟨q1, r1, m1⟩ ⟨pc1, link1, sp1, g1, src1, len1, cap1, copied⟩ => ?_
  dsimp only at pc1 link1 sp1 g1 src1 len1 cap1 copied
  have c1 : Changes (twiceRanges f) m m1 :=
    copy_changes copied ⟨_, .head _, 64, by simp [word], by dsimp only; omega⟩
  have s1 := twice_spent fr c1
  have fr1 := twice_frame fr s1
  have link2 : readLE m1 f 8 = link := by
    have far : DisjointRead (f + word 64) 32 (f + word 0) 8 :=
      frame_apart (size := 192) write.1 (by decide) (by decide) (by decide)
    rw [show f + word 0 = f from BitVec.add_zero _] at far
    exact (copied.1 _ _ far).trans home
  refine sum ⟨q1, r1, m1⟩ one out {
    pc := pc1
    even := by
      dsimp only
      rw [link1]
      decide
    frame := by
      dsimp only
      rw [sp1, g1, thread]
      exact fr1.enter le_rfl (by dsimp only; omega)
    source := by
      dsimp only
      rw [sp1, src1, long]
      exact twice_copy fr1
    contents := fun i hi => by
      dsimp only
      rw [src1, copied.2 i (by omega), digest i (by omega), List.getD_eq_getElem _ _ hi]
    size := by
      dsimp only
      rw [len1, cap1, long]
      decide
    small := by omega } (by have := s1.grown.room; dsimp only; omega)
    fun ⟨q2, r2, m2⟩ ⟨pc2, sp2, g2⟩ digest2 spent2 => ?_
  dsimp only at pc2 sp2 g2 digest2 spent2
  rw [sp1] at sp2 digest2 spent2
  rw [link1] at pc2
  subst pc2
  have s2 := twice_call spent2
  have fr2 := twice_frame fr1 s2
  refine .block (twice_last text.1 (text.now fr2) sp2 read write fr.aligned
    ((twice_link fr1 spent2).trans link2) even) fun ⟨q3, r3, m3⟩ ⟨pc3, sp3, g3, digest3, c3⟩ => ?_
  refine k _ pc3 sp3 (g3.trans (g2.trans (g1.trans thread)))
    (fun i hi => (digest3 i hi).trans (digest2 i hi)) ?_
  exact (s.trans (s1.trans (s2.trans (twice_spent fr2 c3)))).weaken (by omega)

/-- The function is a hash routine for double SHA-256. -/
theorem twice_routine
    (sum : HashRoutine p lib H I start btcdRV64Sha256TrampolineBase 32 depth fee Sha256.sha256)
    (text : Linked p I start (btcdRV64DoubleHashHBase, btcdRV64DoubleHashH)) :
    HashRoutine p lib H I start btcdRV64DoubleHashHBase 32 (depth + 128) (fee + fee)
      Sha256.sha256d := by
  intro ⟨q, r, m⟩ bytes out h room k
  obtain rfl : q = btcdRV64DoubleHashHBase := h.pc
  have outer := h.frame
  have even := h.even
  have source := h.source
  have contents := h.contents
  have size := h.size
  dsimp only at outer room k even source contents size
  generalize fe : r 2 - word 128 = f
  have top : r 2 = f + word 128 := by rw [← fe, BitVec.sub_add_cancel]
  have fr : GoFrame p H ⟨f, depth, 192⟩ (r 27) I start m :=
    fe ▸ outer.callee (by dsimp only; omega) (by dsimp only; omega) (by decide)
  have src : Source p H ⟨f, depth, 192⟩ m (r 10) bytes.length :=
    fe ▸ source.callee outer.held (by dsimp only; omega) (by dsimp only; omega)
  have write := fr.held.base fr.held.write
  refine .block (twice_start text.1 (text.now fr) top ⟨fr.guard.1, fr.guard.2.1⟩ ?_ write
    fr.aligned) fun ⟨q1, r1, m1⟩ ⟨pc1, link1, sp1, same1, home1, c1⟩ => ?_
  · have bound := outer.bound
    rw [← outer.read outer.guard.2.2] at bound
    dsimp only at bound
    rw [← top]
    omega
  dsimp only at pc1 link1 sp1 same1 home1 c1
  have s1 := twice_spent fr c1
  have fr1 := twice_frame fr s1
  have g1 : r1 27 = r 27 := same1 27 (by decide) (by decide) (by decide) (by decide)
  have a10 : r1 10 = r 10 := same1 10 (by decide) (by decide) (by decide) (by decide)
  have a11 : r1 11 = r 11 := same1 11 (by decide) (by decide) (by decide) (by decide)
  have a12 : r1 12 = r 12 := same1 12 (by decide) (by decide) (by decide) (by decide)
  refine sum ⟨q1, r1, m1⟩ bytes out {
    pc := pc1
    even := by
      dsimp only
      rw [link1]
      decide
    frame := by
      dsimp only
      rw [sp1, g1]
      exact fr1.enter le_rfl (by dsimp only; omega)
    source := by
      dsimp only
      rw [sp1, a10]
      exact (src.grown s1.grown).enter fr1 le_rfl (by dsimp only; omega)
    contents := fun i hi => by
      dsimp only
      rw [a10, ← contents i hi]
      refine src.still s1 (fun r one j hj => ?_) i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at one
      rcases one with rfl | rfl <;>
        exact fr.held.off_high (src.2.2.2 j hj) (by dsimp only; omega)
    size := by
      dsimp only
      rw [a11, a12]
      exact size
    small := h.small } (by have := s1.grown.room; dsimp only; omega)
    fun ⟨q2, r2, m2⟩ ⟨pc2, sp2, g2⟩ digest2 spent2 => ?_
  dsimp only at pc2 sp2 g2 digest2 spent2
  rw [sp1] at sp2 digest2 spent2
  rw [link1] at pc2
  subst pc2
  have s2 := twice_call spent2
  refine twice_rest sum text sp2 (g2.trans g1) (twice_frame fr1 s2)
    ((twice_link fr1 spent2).trans home1) even (Sha256.sha256_length _) digest2 (s1.trans s2)
    (by have := (s1.trans s2).grown.room; omega) fun t back sp g digest spent => ?_
  refine k t ⟨back, sp.trans top.symm, g⟩ (fun i hi => ?_) ?_
  · rw [top, show f + word 128 + word 8 = f + word 136 by rw [BitVec.add_assoc]; rfl]
    exact digest i hi
  subst fe
  refine (outer.rise (k := 128) (by dsimp only; omega) spent ?_).weaken (by omega)
  intro r one
  simp only [List.mem_cons, List.not_mem_nil, or_false] at one
  rcases one with rfl | rfl
  · exact .inl ⟨0, rfl, le_rfl⟩
  refine .inr ⟨_, .head _, 0, ?_, le_rfl⟩
  dsimp only
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

end BtcLean.Impl.ISA.RV64.Digest
