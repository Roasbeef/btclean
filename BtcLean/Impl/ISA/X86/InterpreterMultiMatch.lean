import BtcLean.Impl.ISA.X86.InterpreterMultiCleanCode
import BtcLean.Impl.ISA.X86.InterpreterMultiCopy
import BtcLean.Impl.ISA.X86.InterpreterMultiDrop
import BtcLean.Impl.ISA.X86.InterpreterMultiWalk

/-!
  # The middle of CHECKMULTISIG on x86-64

  After the counts are known the handler copies the script code, removes the
  signatures from it for legacy scripts, and matches the signatures with the
  keys. With no signature it goes to the cleanup at once.

  Checked claims:
  * The handler reaches the cleanup with the answer of the reference in the
    low byte of R13, or the error exit for a bad DER signature.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter.Multi

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Core.SecpParse (Faithful)
open BtcLean.Impl.ISA.Spend (resume resume_nil resume_enough)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open BtcLean.Script (Context SigVersion CheckContext)
open BtcLean.Script.Interpreter (matchSignatures matchSignatures_nil)
open BtcLean.Secp256k1 (Point)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start first : Memory} {fs old out table tx cache : Word} {E : EvalCall}
  {mine : List (Word × Nat)} {k n i keys sigs room outCap : Nat}
  {last : List UInt8} {rows : List StackRow} {q : Nat → Word} {u : State}
  {post : State → Prop} {ctx : CheckContext} {c : Context}
  {encode : Point → Vector UInt8 64} {pair : Nat → Nat → Vector UInt8 64}

/-- The elements are counted from the top. -/
theorem stackItems_get (lt : i < (stackItems rows).length) :
    (stackItems rows)[i] =
      (rows[rows.length - (i + 1)]'(by rw [stackItems_length] at lt; omega)).bytes := by
  simp only [stackItems, List.getElem_reverse, List.getElem_map, List.length_map]
  congr 2
  omega

/-- The signatures of the reference, from the top. -/
def signatures (rows : List StackRow) (keys sigs : Nat) : List (List UInt8) :=
  ((stackItems rows).drop (keys + 2)).take sigs

/-- The keys of the reference, from the top. -/
def pubkeys (rows : List StackRow) (keys : Nat) : List (List UInt8) :=
  ((stackItems rows).drop 1).take keys

/-- The script code of the reference. -/
def signedCode (E : EvalCall) (version : SigVersion) (rows : List StackRow) (keys sigs : Nat) :
    List UInt8 :=
  (signatures rows keys sigs).foldl (stripped version) E.scriptCode

/-- The answer of the matching loop. -/
def matched (E : EvalCall) (c : Context) (rows : List StackRow) (keys sigs : Nat) :
    Except Script.ScriptError Bool :=
  matchSignatures c (signedCode E c.sigVersion rows keys sigs) (signatures rows keys sigs)
    (pubkeys rows keys)

/-- The handler copies the script code and matches the signatures. -/
theorem matchPhase (sha : lib.Covers (CoreSha.library p))
    (secp : lib.Covers (secpLibrary p encode pair)) (faithful : Faithful encode pair)
    (checker : c.checker = ctx.spendChecker.signatureChecker none none)
    (ph : Phase p H lib S base start fs E mine (k + 402) first n old room last out outCap rows)
    (spend : EvalSpend p H lib S base E table tx cache ctx c.flags c.sigVersion)
    (within : E.separator ≤ E.code.length) (few : keys ≤ 20) (good : sigs ≤ keys)
    (enough : keys + 3 + sigs ≤ rows.length)
    (keysAt : readLE first (E.sp + 44#64) 4 = word keys)
    (totalAt : readLE first (E.sp + 40#64) 4 = word (keys + 3 + sigs))
    (leftAt : readLE first (E.sp + 48#64) 4 = word sigs)
    (indexAt : readLE first (E.sp + 56#64) 4 = word (keys + 3))
    (site : CallSite E.sp fs q (evalEntry + 15983) u) (mem : u.mem = first)
    (frame : q 5 = E.sp + 1840#64) (yes : q 13 = 1) (count : q 15 = word keys)
    (one : u.regs 1 = out) (eight : u.regs 8 = out + word (24 * rows.length))
    (nine : u.regs 9 = word sigs)
    (answer : ∀ ok, matched E c rows keys sigs = .ok ok → ∀ v g d cap,
      CallSite E.sp fs g (evalEntry + 16325) v → SameFrame g q →
      (g 13).truncate 8 = (if ok then (1 : BitVec 8) else 0) → g 15 = word (keys + 2 + sigs) →
      v.regs 0 = out → v.regs 6 = out + word (24 * rows.length) →
      Middle H S first E true (k + 1) d cap (signedCode E c.sigVersion rows keys sigs) [] v.mem →
      Served p lib post v)
    (refuse : matched E c rows keys sigs = .error .sigDer → ∀ v g d cap,
      CallSite E.sp fs g (evalEntry + 16726) v → SameFrame g q →
      readLE v.mem E.err 4 = word 23 →
      Middle H S first E true (k + 1) d cap (signedCode E c.sigVersion rows keys sigs) [] v.mem →
      Served p lib post v) : Served p lib post u := by
  have room' := ph.fixed.frame.room ph.fixed.ses (by decide)
  refine copyPhase (k := k + 401) ph within site mem frame one eight nine
    fun v d cap x site one eight nine mid => ?_
  have linked := ph.linked mid.work
  obtain ⟨extra, budget⟩ : ∃ extra, 401 = 1 + extra + keys + 19 * sigs :=
    ⟨400 - keys - 19 * sigs, by omega⟩
  have vecAt := ph.cell mid.keeps (o := 160#64) (i := 8) (v := E.vec) (by decide)
    (by simp [EvalCall.cells])
  have readVec : UserSpan p.readable E.vec 24 :=
    span_part ph.fixed.ses.read ph.fixed.inside (by decide : 24 < 2 ^ 47)
  have total := (ph.slot mid.keeps (o := 40#64) (i := 4) (by decide)).trans totalAt
  have header := ph.header mid.keeps
  obtain ⟨pc, r, f, m0, fs0⟩ := v
  obtain ⟨rfl, top, kept, rfl, df⟩ := site
  dsimp only at *
  have kept' := calleeSaved_all.mp kept
  simp only [put_apply, Nat.reduceEqDiff, ↓reduceIte] at kept'
  obtain ⟨-, t, path, tls, mem1, same, state⟩ := dropStart (f := f) (fs := fs0) linked nine
    (kept'.2.2.2.2.2.trans count) few good
  have df1 := path.direction.trans df
  refine .code path ?_
  have regs (j : Nat) (mem : j ∈ [1, 4, 5, 8, 12, 14]) := same j mem
  have frame1 : t.regs 5 = E.sp + 1840#64 := (regs 5 (by simp)).trans (kept'.2.1.trans frame)
  have top1 : t.regs 4 = E.sp := (regs 4 (by simp)).trans top
  have fields : SameFrame t.regs q := ⟨(regs 5 (by simp)).trans kept'.2.1,
    (regs 12 (by simp)).trans kept'.2.2.1, (regs 14 (by simp)).trans kept'.2.2.2.2.1⟩
  have linked1 : Linked p t.mem := mem1 ▸ linked
  have mid1 := mem1.symm ▸ mid
  have codeSmall : slack E.scriptCode.length ≤ heapLimit := by
    have := ph.fixed.short ph.notTap
    have : E.scriptCode.length = E.code.length - E.separator := List.length_drop
    unfold slack heapLimit
    omega
  by_cases none : sigs = 0
  · rw [ite_eq_left none] at state
    obtain ⟨pc, r13⟩ := state
    obtain ⟨pc1, r1, f1, m1, fs1⟩ := t
    dsimp only at *
    subst pc tls mem1
    obtain ⟨-, w, path2, pc, tls, mem2, r15, r0, r6, same2⟩ := cleanEnter (f := f1) (fs := fs1)
      linked1 room' frame1 total (by omega) (by omega) vecAt readVec header.1 header.2
    have df2 := path2.direction.trans df1
    refine .code path2 (answer true ?_ w w.regs d cap
      ⟨pc, (same2 4 (by simp)).trans top1, fun _ _ => rfl, tls, df2⟩
      ⟨(same2 5 (by simp)).trans fields.1, (same2 12 (by simp)).trans fields.2.1,
        (same2 14 (by simp)).trans fields.2.2⟩ ?_ ?_ r0 r6 ?_)
    · simp only [matched, signatures, none, List.take_zero, matchSignatures_nil]
    · rw [same2 13 (by simp), r13, kept'.2.2.2.1, yes]
      rfl
    · rw [r15]
      congr 1
      omega
    · rw [mem2]
      simp only [signedCode, signatures, none, List.take_zero, List.foldl_nil]
      exact (show k + 401 = k + 1 + 400 by omega) ▸ mid1.widen |>.fewer
  · rw [ite_eq_right none] at state
    obtain ⟨pc, r15, r3, r13⟩ := state
    have length : (signatures rows keys sigs).length = sigs := by
      simp [signatures, stackItems_length]
      omega
    have length2 : (pubkeys rows keys).length = keys := by
      simp [pubkeys, stackItems_length]
      omega
    have getSig (i : Nat) (lt : i < (signatures rows keys sigs).length) :
        (signatures rows keys sigs)[i] = (rows[rows.length - (keys + 3 + i)]'(by omega)).bytes := by
      simp only [signatures, List.getElem_take, List.getElem_drop, stackItems_get]
      congr 2
      omega
    have getKey (i : Nat) (lt : i < (pubkeys rows keys).length) :
        (pubkeys rows keys)[i] = (rows[rows.length - (2 + i)]'(by omega)).bytes := by
      simp only [pubkeys, List.getElem_take, List.getElem_drop, stackItems_get]
      congr 2
      omega
    refine dropLoop (k := k + 1 + extra + keys) ph spend (signatures rows keys sigs) (e := keys + 3)
      (q := t.regs) (by rw [← List.length_pos_iff, length]; omega)
      ((by rw [length]; omega : k + 401 = k + 1 + extra + keys +
        19 * (signatures rows keys sigs).length) ▸ mid1) codeSmall
      ⟨pc, top1, fun _ _ => rfl, tls, df1⟩ frame1 ((regs 1 (by simp)).trans one)
      ((regs 8 (by simp)).trans eight) r15 r3 (by rw [length]; exact r13) (by omega)
      (by rw [length]; omega) (fun i lt => getSig i lt) fun v d cap site one eight mid => ?_
    have slots : Counters v.mem E (keys + 3) (signatures rows keys sigs).length keys :=
      ⟨(ph.quiet mid.keeps (o := 56#64) (i := 4) (by decide) (by decide)).trans indexAt,
        ((ph.quiet mid.keeps (o := 48#64) (i := 4) (by decide) (by decide)).trans leftAt).trans
          (by rw [length]),
        (ph.slot mid.keeps (o := 44#64) (i := 4) (by decide)).trans keysAt⟩
    have linked2 := ph.linked mid.work
    have kept2 := calleeSaved_all.mp site.kept
    simp only [put_apply, Nat.reduceEqDiff, ↓reduceIte] at kept2
    obtain ⟨pc2, r2, f2, m2, fs2⟩ := v
    obtain ⟨rfl, top2, -, tls2, df2⟩ := site
    dsimp only at *
    obtain ⟨-, w, path2, pc3, tls3, mem3, regs3⟩ := walkStart (r := r2) (f := f2)
      (fs := fs2) linked2
    have at3 (j : Nat) (ne : j ≠ 15) : w.regs j = r2 j := by rw [regs3]; simp [put_apply, ne]
    refine .code path2 ?_
    refine walkLoop (k := k + 1 + extra) sha secp faithful checker ph spend (pubkeys rows keys)
      (signatures rows keys sigs) (a := keys + 3) (b := 2) (q := w.regs)
      (by rw [← List.length_pos_iff, length]; omega) (by rw [length, length2]; exact good)
      (by rw [length2, mem3]; exact mid.widen)
      ⟨pc3, (at3 4 (by decide)).trans top2, fun _ _ => rfl, tls3.trans tls2,
        path2.direction.trans df2⟩
      ((at3 5 (by decide)).trans (kept2.2.1.trans frame1)) ((at3 1 (by decide)).trans one)
      ((at3 8 (by decide)).trans eight) (mem3 ▸ slots) (by rw [regs3]; rfl) (by omega) (by omega)
      few (by rw [length2]; omega) (by rw [length]; omega)
      (fun i lt => ⟨by omega, getSig i lt⟩) (fun i lt => ⟨by omega, getKey i lt⟩) ?_
    have fields2 : SameFrame w.regs q := ⟨((at3 5 (by decide)).trans kept2.2.1).trans fields.1,
      ((at3 12 (by decide)).trans kept2.2.2.1).trans fields.2.1,
      ((at3 14 (by decide)).trans kept2.2.2.2.2.1).trans fields.2.2⟩
    have both : resume c (signedCode E c.sigVersion rows keys sigs) (signatures rows keys sigs)
        (pubkeys rows keys) = matched E c rows keys sigs :=
      resume_enough (by rw [length, length2]; exact good)
    refine ⟨fun ok eq v g site fields3 bit zero three mid => ?_,
      fun eq v g site fields3 status mid => ?_⟩
    · have linked4 := ph.linked mid.work
      have total2 := (ph.slot mid.keeps (o := 40#64) (i := 4) (by decide)).trans totalAt
      have kept4 := calleeSaved_all.mp site.kept
      obtain ⟨pc4, r4, f4, m4, fs4⟩ := v
      obtain ⟨rfl, top4, -, tls4, df4⟩ := site
      dsimp only at *
      obtain ⟨-, x, path5, pc5, tls5, mem5, r15, r6, same5⟩ := walkDone (f := f4) (fs := fs4)
        linked4 room' (kept4.2.1.trans (fields3.1.trans (fields2.1.trans frame))) total2 (by omega)
        (by omega)
      refine .code path5 (answer ok (both ▸ eq) x x.regs d cap
        ⟨pc5, (same5 4 (by simp)).trans top4, fun _ _ => rfl, tls5.trans tls4,
          path5.direction.trans df4⟩
        ⟨((same5 5 (by simp)).trans kept4.2.1).trans (fields3.1.trans fields2.1),
          ((same5 12 (by simp)).trans kept4.2.2.1).trans (fields3.2.1.trans fields2.2.1),
          ((same5 14 (by simp)).trans kept4.2.2.2.2.1).trans (fields3.2.2.trans fields2.2.2)⟩
        ?_ ?_ ((same5 0 (by simp)).trans zero) (r6.trans (kept4.1.trans three)) ?_)
      · rw [same5 13 (by simp), kept4.2.2.2.1]
        exact bit
      · rw [r15]
        congr 1
        omega
      · rw [mem5]
        exact mid.fewer
    · exact refuse (both ▸ eq) v g d cap (tls2 ▸ site) ⟨fields3.1.trans fields2.1,
        fields3.2.1.trans fields2.2.1, fields3.2.2.trans fields2.2.2⟩ status mid.fewer

end BtcLean.Impl.ISA.X86.Interpreter.Multi
