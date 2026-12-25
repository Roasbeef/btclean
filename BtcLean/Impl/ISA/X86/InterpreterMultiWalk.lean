import BtcLean.Impl.ISA.Spend.MultisigStep
import BtcLean.Impl.ISA.X86.CheckSigLinkedHelper
import BtcLean.Impl.ISA.X86.InterpreterMultiMiddle
import BtcLean.Impl.ISA.X86.InterpreterMultiWalkCode
import BtcLean.Impl.ISA.X86.InterpreterMultiWalkCounters

/-!
  # The match of signatures and keys on x86-64

  Checked claims:
  * One round checks the encoding of a signature and of a key and asks the
    signature checker.
  * `walkLoop`: the loop has the result of the reference walk, including the
    error for a signature that is not strict DER.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter.Multi

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Core.SecpParse (Faithful)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Spend (resume)
open BtcLean.Impl.ISA.X86.CheckSig
open BtcLean.Script (SigVersion SpendContext Context)
open BtcLean.Script.Interpreter (checkSignatureEncoding)
open BtcLean.Secp256k1 (Point)
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start first m heap : Memory} {fs data old out table tx cache o : Word} {E : EvalCall}
  {mine more rs : List (Word × Nat)} {k j n i a b left keys cap room outCap : Nat}
  {code last : List UInt8} {rows : List StackRow} {q g : Nat → Word} {u : State}
  {post : State → Prop} {ctx : SpendContext} {c : Context}
  {encode : Point → Vector UInt8 64} {pair : Nat → Nat → Vector UInt8 64}

/-- What the walk leaves behind. -/
structure Walked (p : Permissions) (H : Heap (Data p)) (lib : Library) (post : State → Prop)
    (S : Word × Nat) (first : Memory) (fs : Word) (E : EvalCall) (k : Nat) (data : Word) (cap : Nat)
    (code : List UInt8) (out : Word) (count : Nat) (q : Nat → Word)
    (answer : Except Script.ScriptError Bool) : Prop where
  /-- An answer is in the low byte of R13. -/
  good : ∀ ok, answer = .ok ok → ∀ v g, CallSite E.sp fs g (evalEntry + 17339) v →
    SameFrame g q → (g 13).truncate 8 = (if ok then (1 : BitVec 8) else 0) → v.regs 0 = out →
    g 3 = out + word (24 * count) → Middle H S first E true k data cap code []
      v.mem → Served p lib post v
  /-- The only error is a bad DER signature. -/
  bad : answer = .error .sigDer → ∀ v g, CallSite E.sp fs g (evalEntry + 16726) v → SameFrame g q →
    readLE v.mem E.err 4 = word 23 → Middle H S first E true k data cap code [] v.mem →
    Served p lib post v

/-- The loop has the result of the reference walk. -/
theorem walkLoop (sha : lib.Covers (CoreSha.library p))
    (secp : lib.Covers (secpLibrary p encode pair)) (faithful : Faithful encode pair)
    (checker : c.checker = ctx.signatureChecker none none)
    (ph : Phase p H lib S base start fs E mine j first n old room last out outCap rows)
    (spend : EvalSpend p H S base E table tx cache ctx c.flags c.sigVersion) :
    ∀ (ks sigs : List (List UInt8)) {a b : Nat} {q : Nat → Word} {u : State}, sigs ≠ [] →
    sigs.length ≤ ks.length → Middle H S first E true (k + ks.length) data cap code [] u.mem →
    CallSite E.sp fs q (evalEntry + 16840) u → q 5 = E.sp + 1840#64 → u.regs 1 = out →
    u.regs 8 = out + word (24 * rows.length) → Counters u.mem E a sigs.length keys →
    q 15 = -word b → ∀ _pos : 0 < a, ∀ _pos' : 1 < b, keys ≤ 20 → keys + 2 = b + ks.length →
    a + sigs.length ≤ 63 →
    (∀ i (lt : i < sigs.length), ∃ lt' : a + i ≤ rows.length,
      sigs[i] = (rows[rows.length - (a + i)]'(by omega)).bytes) →
    (∀ i (lt : i < ks.length), ∃ lt' : b + i ≤ rows.length,
      ks[i] = (rows[rows.length - (b + i)]'(by omega)).bytes) →
    Walked p H lib post S first fs E k data cap code out rows.length q (resume c code sigs ks) →
    Served p lib post u := by
  intro ks
  induction ks with
  | nil =>
    intro sigs a b q u some enough
    exact absurd (List.length_eq_zero_iff.mp (Nat.le_zero.mp enough)) some
  | cons key ks ih =>
    intro sigs a b q u some enough mid site frame one eight slots keyAt pos pos' few total wide
      sigEach keyEach done
    obtain ⟨sig, sigs, rfl⟩ := List.exists_cons_of_ne_nil some
    simp only [List.length_cons] at *
    have fixed := ph.fixed
    have ses := ph.ses
    have room' := fixed.frame.room ses (by decide)
    have fits := le_trans ph.stage.stack.fits ph.stage.stack.small
    have readVec : UserSpan p.readable E.vec 24 :=
      span_part ses.read fixed.inside (by decide : 24 < 2 ^ 47)
    obtain ⟨le, sigIs⟩ := sigEach 0 (by omega)
    obtain ⟨le', keyIs⟩ := keyEach 0 (by omega)
    simp only [List.getElem_cons_zero, Nat.add_zero] at sigIs keyIs le le'
    rw [Spend.resume_cons (by omega), sigIs, keyIs, checker] at done
    refine walkRules ph spend mid site frame one eight slots keyAt pos le (by omega) (by omega) le'
      (fun good v g site same fifteen sigAt keyAt2 bit slots mid => ?_)
      fun bad v g site same status mid => ?_
    · rw [good] at done
      rw [show k + (ks.length + 1) = k + ks.length + 1 by omega] at mid
      refine walkCheck (c := c) sha secp faithful ph spend mid site (same.1.trans frame) bit slots
        sigAt keyAt2 (by omega) (by omega) fun v site bit slots mid => ?_
      have linked := ph.linked mid.work
      obtain ⟨head, end_⟩ := ph.header mid.keeps
      have vecAt := ph.cell mid.keeps (o := 160#64) (i := 8) (by decide)
        (by simp [EvalCall.cells] : (160#64, 8, E.vec) ∈ E.cells)
      obtain ⟨pc, r, f, m0, fs0⟩ := v
      obtain ⟨rfl, top, kept, rfl, df⟩ := site
      dsimp only at *
      have kept' := calleeSaved_all.mp kept
      change Walked p H lib post S first fs0 E k data cap code out rows.length q
        (if ctx.checkEcdsa _ _ code c.sigVersion then resume c code sigs ks
          else resume c code (_ :: sigs) ks) at done
      generalize ctx.checkEcdsa _ _ code c.sigVersion = ok at bit done
      obtain ⟨-, t, path, heap, keep, index, left_, mem, tls, regs, fifteen', zero, one, three,
        eight,
        answer, pc⟩ := walkNext (f := f) (fs := fs0) linked room'
          ((kept'.2.1.trans same.1).trans frame) bit slots.index slots.left slots.keys
          (kept'.2.2.2.2.2.trans (fifteen.trans keyAt)) vecAt readVec head end_ fixed.apart.reads
            few
          (by omega) (by omega) (by omega) (by omega)
      subst mem
      have mid2 := mid.stores fixed keep (by decide) (by decide) (by decide)
      have keysAt : readLE t.mem (E.sp + 44#64) 4 = word keys := by
        refine (keep.read (StackBlock.clearSpot E.sp _ _ (by decide))).trans slots.keys
      have df1 := path.direction.trans df
      have frameT : SameFrame t.regs q := ⟨((regs 5 (by simp)).trans kept'.2.1).trans same.1,
        ((regs 12 (by simp)).trans kept'.2.2.1).trans same.2.1,
        ((regs 14 (by simp)).trans kept'.2.2.2.2.1).trans same.2.2⟩
      have rest : keys + 1 - b = ks.length := by omega
      rw [rest] at answer pc
      have goal : ∀ rem : List (List UInt8), rem.length = sigs.length + 1 - ok.toNat →
          Walked p H lib post S first fs0 E k data cap code out rows.length q
            (resume c code rem ks) →
          (∀ i (lt : i < rem.length), ∃ lt' : a + ok.toNat + i ≤ rows.length,
            rem[i] = (rows[rows.length - (a + ok.toNat + i)]'(by omega)).bytes) →
          Served p lib post t := by
        intro rem size done each
        rw [← size] at answer pc left_
        by_cases stop : rem.length = 0 ∨ ks.length < rem.length
        · rw [ite_eq_left stop] at pc
          refine done.good (decide (rem.length ≤ ks.length)) ?_ t t.regs
            ⟨pc, (regs 4 (by simp)).trans top, fun _ _ => rfl, tls, df1⟩ frameT ?_ zero three
            mid2.fewer
          · rcases stop with none | short
            · rw [List.length_eq_zero_iff.mp none, Spend.resume_nil]
              simp
            · rw [Spend.resume_short short]
              simp [short]
          · rw [answer]
            by_cases le : rem.length ≤ ks.length <;> simp [le]
        · rw [ite_eq_right stop] at pc
          push Not at stop
          refine ih rem (by rintro rfl; simp at stop) stop.2 mid2 (q := t.regs)
            ⟨pc, (regs 4 (by simp)).trans top, fun _ _ => rfl, tls, df1⟩ (frameT.1.trans frame) one
            eight ⟨index, left_, keysAt⟩ fifteen' (by omega) (by omega) few (by omega) (by
              cases ok <;> simp at size ⊢ <;> omega) each (fun i lt => ?_) ?_
          · obtain ⟨le, eq⟩ := keyEach (i + 1) (by omega)
            refine ⟨by omega, ?_⟩
            simp only [List.getElem_cons_succ] at eq
            rw [eq]
            simp only [show b + (i + 1) = b + 1 + i by omega]
          · exact ⟨fun ok eq v g site same => done.good ok eq v g site
              ⟨same.1.trans frameT.1, same.2.1.trans frameT.2.1, same.2.2.trans frameT.2.2⟩,
              fun eq v g site same => done.bad eq v g site
              ⟨same.1.trans frameT.1, same.2.1.trans frameT.2.1, same.2.2.trans frameT.2.2⟩⟩
      refine .code path ?_
      cases ok
      · refine goal (_ :: sigs) (by simp) (by simpa using done) fun i lt => ?_
        obtain ⟨le, eq⟩ := sigEach i (by simpa using lt)
        rw [← sigIs]
        exact ⟨by simpa using le, by simpa using eq⟩
      · refine goal sigs (by simp) (by simpa using done) fun i lt => ?_
        obtain ⟨le, eq⟩ := sigEach (i + 1) (by omega)
        simp only [List.getElem_cons_succ] at eq
        simp only [Bool.toNat_true]
        refine ⟨by omega, ?_⟩
        rw [eq]
        simp only [show a + (i + 1) = a + 1 + i by omega]
    · rw [bad] at done
      exact done.bad rfl v g site same status mid.fewer

end BtcLean.Impl.ISA.X86.Interpreter.Multi
