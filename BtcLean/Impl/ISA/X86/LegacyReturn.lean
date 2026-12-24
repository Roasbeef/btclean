import BtcLean.Impl.ISA.X86.GoMove
import BtcLean.Impl.ISA.X86.LegacySetup

/-!
  # The hash call and the return of calcSignatureHash on x86-64

  Checked claims:
  * The routine allocates its result, builds a closure over the edited copy in
    its frame and passes it to DoubleHashRaw.
  * It returns the hash in its new buffer.
-/

namespace BtcLean.Impl.ISA.X86.Legacy

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {H : GoHeap} {sp g link tx ptr len cap ins outs lenIn capIn lenOut
  capOut out : Word} {kind version time : BitVec 32} {depth index cost : Nat} {I : Word → Prop}
  {start mem : Memory} {l : Fields} {s : State}

/-- The routine asks for the buffer of its result. -/
theorem askResult (h : Kept p H layout sp g depth I start mem l cost s.mem)
    (code : Linked p I start (here, btcdAMD64CalcSignatureHash)) (user : Canonical p)
    (deep : 8 ≤ depth) (run : Runs (here + 593) sp g s) :
    CheckedArrives p s fun u => Enters btcdAMD64NewObjectBase (here + 605) sp g s.mem u ∧
      u.regs 0 = GoType.hash.base := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run []
  exact ⟨h.below user deep, by dsimp only; decide, _, .refl,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩,
    (by decide : here + 2563840#64 = btcdAMD64SingleTypeBase)⟩

/-- The closure and the address of the result. -/
abbrev closure (sp out : Word) (kind : BitVec 32) : Fields :=
  [(200, 8, btcdAMD64CalcSignatureHashFuncBase), (208, 8, sp + 64), (216, 4, kind.zeroExtend 64),
    (224, 8, out)]

/-- The routine builds the closure and calls DoubleHashRaw. -/
theorem askHash (h : Kept p H layout sp g depth I start mem
      (work ins outs lenIn capIn lenOut capOut version time ++
        script ptr len cap link tx kind index) cost s.mem)
    (code : Linked p I start (here, btcdAMD64CalcSignatureHash)) (user : Canonical p)
    (deep : 8 ≤ depth) (run : Runs (here + 605) sp g s) (r0 : s.regs 0 = out) :
    CheckedArrives p s fun u => ∃ q, Kept p H layout sp g depth I start mem
        (closure sp out kind ++ work ins outs lenIn capIn lenOut capOut version time ++
          [(240, 8, link)]) cost q ∧
      Enters btcdAMD64DoubleHashRawBase (here + 668) sp g q u ∧ u.regs 0 = sp + 200 := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_store user code h text run 224 8 out r0
  have func : here + 1024#64 = btcdAMD64CalcSignatureHashFuncBase := by decide
  go_step text run [func]
  go_put user code h text 200 8 btcdAMD64CalcSignatureHashFuncBase rfl
  go_store user code h text run 208 8 (sp + 64) rfl
  go_step text run [known% h 272 4 (kind.zeroExtend 64), low_half]
  refine ⟨h.get user 272 4 (by decide), ?_⟩
  go_half user code h text 216 kind
  go_forget h (closure sp out kind ++ work ins outs lenIn capIn lenOut capOut version time ++
    [(240, 8, link)])
  go_step text run []
  exact ⟨h.below user deep, by dsimp only; decide, _, .refl, _, h,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl⟩

/-- The routine moves the hash to its result and returns. -/
theorem leave
    (h : Kept p H layout sp g depth I start mem [(224, 8, out), (240, 8, link)] cost s.mem)
    (code : Linked p I start (here, btcdAMD64CalcSignatureHash)) (user : Canonical p)
    (canonical : link.toNat < 2 ^ 47) (run : Runs (here + 668) sp g s)
    (own : GoOwned p H ⟨sp, depth, layout.top⟩ I out 32 s.mem)
    (free : ∀ i, i < 32 → ¬H.live mem (out + word i)) :
    CheckedArrives p s fun u => Runs link (sp + word 248) g u ∧ u.regs 0 = out ∧
      u.regs 3 = 32 ∧ u.regs 1 = 32 ∧ u.mem = moved s.mem sp out ∧
      Kept p H layout sp g depth I start mem [(224, 8, out), (240, 8, link)] cost u.mem := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  x86_block text
  simp only [zero_add_word, add_zero_word, run.stack, known% h 224 8 out]
  have fits : 32 ≤ layout.top := by decide
  have access := move_access user h.frame own fits
  have next := halfMoved_read h.frame own fits
  have text' := moved_code (sp := sp) user own text ex
  have text := halfMoved_code (sp := sp) user own text ex
  refine ⟨h.get user 224 8 (by decide), access.1, access.2.1, ?_⟩
  change CheckedArrives p ⟨_, _, _, halfMoved s.mem sp out, _⟩ _
  have full : moved s.mem sp out =
      storeLE 8 (storeLE 8 (halfMoved s.mem sp out) (out + 16) _) _ _ := rfl
  have kept : Kept p H layout sp g depth I start mem [(224, 8, out), (240, 8, link)] cost
      (moved s.mem sp out) := h.object own free (moved_bytes _ _ _).1
  have link' : readLE (moved s.mem sp out) (sp + 240#64) 8 = link :=
    kept.holds (240, 8, link) (by field_mem)
  have popped := kept.get user 232 8 (by decide)
  have linked := kept.get user 240 8 (by decide)
  rw [full] at link' kept text' ⊢
  generalize halfMoved s.mem sp out = m1 at next text text' link' kept ⊢
  x86_block text
  simp only [zero_add_word, next]
  refine ⟨access.2.2.1, access.2.2.2, ?_⟩
  generalize storeLE 8 (storeLE 8 m1 _ _) _ _ = m2 at text' link' kept ⊢
  go_step text' run [link']
  exact ⟨popped, linked, canonical, ⟨rfl, rfl, run.thread, run.low, run.high⟩, kept⟩

end BtcLean.Impl.ISA.X86.Legacy
