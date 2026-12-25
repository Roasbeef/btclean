import BtcLean.Impl.ISA.Spend.MultisigStep
import BtcLean.Impl.ISA.X86.CheckSigLinkedHelper
import BtcLean.Impl.ISA.X86.InterpreterMultiMiddle
import BtcLean.Impl.ISA.X86.InterpreterMultiWalkCode

/-!
  # The record `Counters`

  The slots that the walk reads and writes.

  Checked claims:
  * A call that changes only the stack below the frame keeps every slot.
  * Stores below the frame are such a call.
  * They survive calls.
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

/-- The stack below the frame. -/
def lowRange (E : EvalCall) : Word × Nat := (E.sp + 18446744073709485856#64, 65760)

/-- A call that changes only the stack below the frame keeps every slot. -/
theorem Middle.called (h : Middle H S first E true k data cap code more m)
    (fixed : EvalFixed p H lib S base start fs E) (keep : H.Keeps [lowRange E] m heap)
    (work : HeapWork H S first heap (scriptBlocks data cap ++ more) j) :
    Middle H S first E true j data cap code more heap ∧
      ∀ o i, (o + 65760#64).toNat + i ≤ 67616 → SlotsApart (18446744073709485856#64, 65760) (o, i) →
        readLE heap (E.sp + o) i = readLE m (E.sp + o) i := by
  refine ⟨h.step fixed keep (List.forall_mem_singleton.mpr
    (.inl ⟨lowRange E, List.mem_cons_of_mem _ List.mem_cons_self, .refl⟩))
    (List.forall_mem_singleton.mpr (SlotsApart.spots (r := (18446744073709485856#64, 65760))
      (s := (1024#64, 32)) (by decide))) work, fun o i fit sep => ?_⟩
  exact keep.read (h.work.owned (r := (E.sp + o, i)) ⟨S, List.mem_cons_self,
    fixed.frame.slot o i fit⟩) (Clear.apart (r := (E.sp + o, i))
      (List.forall_mem_singleton.mpr sep.spots))

/-- Stores below the frame are such a call. -/
theorem Middle.below {os : List (Word × Nat)} (h : Middle H S first E true k data cap code more m)
    (fixed : EvalFixed p H lib S base start fs E) (keep : Changes (spots E.sp os) m heap)
    (low : ∀ o ∈ os, (o.1 - 18446744073709485856#64).toNat + o.2 ≤ 65760) :
    Middle H S first E true k data cap code more heap ∧
      ∀ o i, (o + 65760#64).toNat + i ≤ 67616 → SlotsApart (18446744073709485856#64, 65760) (o, i) →
        readLE heap (E.sp + o) i = readLE m (E.sp + o) i := by
  have wide : Changes (spots E.sp [(18446744073709485856#64, 65760)]) m heap :=
    StackBlock.spots_cover keep fun o mem => ⟨_, List.mem_singleton_self _, low o mem⟩
  exact h.called fixed (.changes wide (fixed.frame.owned (os := [(18446744073709485856#64, 65760)])
    h.work (by decide)))
    (fixed.frame.changes h.work wide (by decide))

/-- The slots that the walk reads and writes. -/
structure Counters (m : Memory) (E : EvalCall) (a left keys : Nat) : Prop where
  /-- The position of the next signature. -/
  index : readLE m (E.sp + 56#64) 4 = word a
  /-- The number of signatures left. -/
  left : readLE m (E.sp + 48#64) 4 = word left
  /-- The number of all keys. -/
  keys : readLE m (E.sp + 44#64) 4 = word keys

/-- They survive calls. -/
theorem Counters.called (h : Counters m E a left keys)
    (same : ∀ o i, (o + 65760#64).toNat + i ≤ 67616 →
      SlotsApart (18446744073709485856#64, 65760) (o, i) →
      readLE heap (E.sp + o) i = readLE m (E.sp + o) i) : Counters heap E a left keys :=
  ⟨(same _ _ (by decide) (by decide)).trans h.index,
    (same _ _ (by decide) (by decide)).trans h.left,
    (same _ _ (by decide) (by decide)).trans h.keys⟩

private theorem shift (sp z o : Word) : sp - z + o = sp + (o - z) := by
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_comm (-z), ← BitVec.sub_eq_add_neg]

/-- The three saved registers that the walk does not change. -/
def SameFrame (q g : Nat → Word) : Prop := q 5 = g 5 ∧ q 12 = g 12 ∧ q 14 = g 14

/-- The encodings of the signature and of the key are checked. -/
private theorem walkRules
    (ph : Phase p H lib S base start fs E mine j first n old room last out outCap rows)
    (spend : EvalSpend p H S base E table tx cache ctx c.flags c.sigVersion)
    (mid : Middle H S first E true k data cap code [] u.mem)
    (site : CallSite E.sp fs q (evalEntry + 16840) u) (frame : q 5 = E.sp + 1840#64)
    (one : u.regs 1 = out) (eight : u.regs 8 = out + word (24 * rows.length))
    (slots : Counters u.mem E a left keys) (keyAt : q 15 = -word b)
    (pos : 0 < a) (le : a ≤ rows.length) (few : a < 64) (pos' : 0 < b) (le' : b ≤ rows.length)
    (pass : checkSignatureEncoding c.flags (rows[rows.length - a]'(by omega)).bytes = .ok () →
      ∀ v g, CallSite E.sp fs g (evalEntry + 17221) v → SameFrame g q → g 15 = q 15 →
        g 13 = out + word (24 * (rows.length - a)) → g 3 = out + word (24 * (rows.length - b)) →
        v.regs 0 = 1 → Counters v.mem E a left keys →
        Middle H S first E true k data cap code [] v.mem → Served p lib post v)
    (refuse : checkSignatureEncoding c.flags (rows[rows.length - a]'(by omega)).bytes =
        .error .sigDer →
      ∀ v g, CallSite E.sp fs g (evalEntry + 16726) v → SameFrame g q →
        readLE v.mem E.err 4 = word 23 → Middle H S first E true k data cap code [] v.mem →
        Served p lib post v) : Served p lib post u := by
  have fixed := ph.fixed
  have ses := ph.ses
  have room' := fixed.frame.room ses (by decide)
  have fits := le_trans ph.stage.stack.fits ph.stage.stack.small
  have lt : rows.length - a < rows.length := by omega
  have operand := ph.operand lt
  have small := ph.stage.short _ (List.getElem_mem lt)
  have linked := ph.linked mid.work
  have split (z : Word) : E.sp - z + z = E.sp := BitVec.sub_add_cancel E.sp z
  have inner : StackFrame S 4112 96 (E.sp - 96#64) :=
    fixed.frame.callee (split 96#64).symm (by decide) (by decide) (by decide)
  have inner2 : StackFrame S 4112 32 (E.sp - 32#64) :=
    fixed.frame.callee (split 32#64).symm (by decide) (by decide) (by decide)
  have flagsAt := ph.cell mid.keeps (o := 104#64) (i := 4) (by decide)
    (by simp [EvalCall.cells] : (104#64, 4, E.flags) ∈ E.cells)
  rw [spend.flagsArg] at flagsAt
  have errAt := ph.cell mid.keeps (o := 152#64) (i := 8) (by decide)
    (by simp [EvalCall.cells] : (152#64, 8, E.err) ∈ E.cells)
  obtain ⟨pc, r, f, m0, fs0⟩ := u
  obtain ⟨rfl, top, kept, rfl, df⟩ := site
  dsimp only at *
  have kept' := calleeSaved_all.mp kept
  obtain ⟨-, t, path, call, r7, r6, r2⟩ := walkHead (f := f) (fs := fs0) linked room' top
    (kept'.2.1.trans frame) one eight slots.index (kept'.2.2.2.2.2.trans keyAt) flagsAt errAt pos le
    few pos' le' (by omega)
  have df1 := path.direction.trans df
  have link := call.changes (os := [(18446744073709551608#64, 8)]) .refl (by decide)
  obtain ⟨mid1, same1⟩ := mid.below fixed link (by decide)
  have slots1 := slots.called same1
  have work1 := mid1.work
  generalize hg : put (put r 13 (out + word (24 * (rows.length - a)))) 3
    (out + word (24 * (rows.length - b))) = g at call
  have frameG : SameFrame g q ∧ g 15 = q 15 ∧ g 13 = out + word (24 * (rows.length - a)) ∧
      g 3 = out + word (24 * (rows.length - b)) := by
    subst hg
    simp only [SameFrame, put_apply, Nat.reduceEqDiff, ↓reduceIte, and_true]
    exact ⟨⟨kept'.2.1, kept'.2.2.1, kept'.2.2.2.2.1⟩, kept'.2.2.2.2.2⟩
  clear hg
  rw [← split 96#64] at call
  have begins := operand.begin work1
  have ends := operand.finish work1
  have contents := operand.contents work1
  have writes := err_write fixed
  have clear : DisjointRead E.err 4 (E.sp - 96#64 - BitVec.ofNat 64 4112) 4208 := by
    rw [show E.sp - 96#64 - BitVec.ofNat 64 4112 = E.sp + 18446744073709547408#64 by bv_omega]
    exact (fixed.errApart.mono (E.slot 18446744073709547408#64 4208 (by decide))).symm.reads
  obtain ⟨v, path2, site, heap, keep, state⟩ := signatureRule (sp := E.sp - 96#64)
    (ses.code work1) (inner.room ses (by decide)) call df1 (by decide) ses.tls (inner.guard ses)
    r7 r6 r2 operand.read (operand.away.mono inner.inside).reads begins
    ends small operand.readData (operand.awayData.mono inner.inside).reads
    contents fixed.errSome writes clear (ses.away.mono fixed.errInside).reads
  rw [split] at site
  have keep' : Changes (spots E.sp [(18446744073709551496#64, 8), (18446744073709551512#64, 8),
      (18446744073709551544#64, 8), (18446744073709551560#64, 48)]) t.mem heap := by
    simpa only [spots, List.map_cons, List.map_nil, shift, BitVec.reduceSub] using keep
  obtain ⟨mid2, same2⟩ := mid1.below fixed keep' (by decide)
  have slots2 := slots1.called same2
  rcases state with ⟨good, bit, mem⟩ | ⟨bad, bit, mem⟩
  · rw [← mem] at mid2 slots2
    have linked2 := ph.linked mid2.work
    have flagsAt2 := ph.cell mid2.keeps (o := 104#64) (i := 4) (by decide)
      (by simp [EvalCall.cells] : (104#64, 4, E.flags) ∈ E.cells)
    rw [spend.flagsArg] at flagsAt2
    obtain ⟨pc, r2, f2, m2, fs2⟩ := v
    obtain ⟨rfl, top2, kept2, rfl, df2⟩ := site
    dsimp only at *
    obtain ⟨-, w, path3, call2, -, mask2⟩ := walkKey (f := f2) (fs := fs2) linked2 room' top2
      (((kept2 5 (by simp [calleeSaved])).trans frameG.1.1).trans frame) bit flagsAt2
    have df3 := path3.direction.trans df2
    have link2 := call2.changes (os := [(18446744073709551608#64, 8)]) .refl (by decide)
    obtain ⟨mid3, same3⟩ := mid2.below fixed link2 (by decide)
    have slots3 := slots2.called same3
    rw [← split 32#64] at call2
    obtain ⟨x, path4, site, bit2, keep2⟩ := publicKeyRule (sp := E.sp - 32#64)
      (ses.code mid3.work) (inner2.room ses (by decide)) call2 df3 (by decide) ses.tls
      (inner2.guard ses) mask2
    rw [split] at site
    have keep2' : Changes (spots E.sp [(18446744073709551592#64, 8)]) w.mem x.mem := by
      simpa only [spots, List.map_cons, List.map_nil, shift, BitVec.reduceSub] using keep2
    obtain ⟨mid4, same4⟩ := mid3.below fixed keep2' (by decide)
    exact .code path (.code path2 (.code path3 (.code path4 (pass good x g
      ⟨site.pc, site.top, fun j mem => (site.kept j mem).trans (kept2 j mem), site.tls,
        site.direction⟩ frameG.1 frameG.2.1 frameG.2.2.1 frameG.2.2.2 bit2 (slots3.called same4)
        mid4))))
  · have status : readLE v.mem E.err 4 = word 23 := by
      rw [mem, StackReads.four]
      decide
    have keepErr : Changes [(E.err, 4)] heap v.mem := mem ▸ storeLE_changes
    have inside : ∀ r ∈ [(E.err, 4)], ∃ q ∈ S :: (scriptBlocks data cap ++ []), ISA.Part r q :=
      List.forall_mem_singleton.mpr ⟨S, List.mem_cons_self, fixed.errInside⟩
    have mid3 : Middle H S first E true k data cap code [] v.mem :=
      mid2.step fixed (.changes keepErr fun r mem => mid2.work.owned (inside r mem))
        (List.forall_mem_singleton.mpr (.inl ⟨_, List.mem_cons_self, .refl⟩))
        (List.forall_mem_singleton.mpr (fixed.errApart.mono (E.slot 1024#64 32 (by decide))).symm)
        (mid2.work.changes keepErr inside)
    have linked2 := ph.linked mid3.work
    obtain ⟨pc, r2, f2, m2, fs2⟩ := v
    obtain ⟨rfl, top2, kept2, rfl, df2⟩ := site
    dsimp only at *
    obtain ⟨-, w, path3, pc, tls, mem2, regs⟩ := walkRefuse (f := f2) (fs := fs2) linked2 bit
    exact .code path (.code path2 (.code path3 (refuse bad w g ⟨pc, by rw [regs]; exact top2,
      by rw [regs]; exact kept2, tls, path3.direction.trans df2⟩ frameG.1
        (by rw [mem2]; exact status)
      (mem2 ▸ mid3))))

/-- The checker gets the signature, the key and the copied script code. -/
private theorem walkCheck (sha : lib.Covers (CoreSha.library p))
    (secp : lib.Covers (secpLibrary p encode pair)) (faithful : Faithful encode pair)
    (ph : Phase p H lib S base start fs E mine j first n old room last out outCap rows)
    (spend : EvalSpend p H S base E table tx cache ctx c.flags c.sigVersion)
    (mid : Middle H S first E true (k + 1) data cap code [] u.mem)
    (site : CallSite E.sp fs g (evalEntry + 17221) u) (frame : g 5 = E.sp + 1840#64)
    (pass : u.regs 0 = 1) (slots : Counters u.mem E a left keys)
    (sigAt : g 13 = out + word (24 * i)) (keyAt : g 3 = out + word (24 * b))
    (lt : i < rows.length) (lt' : b < rows.length)
    (next : ∀ v, CallSite E.sp fs g (evalEntry + 17261) v →
      (v.regs 0).truncate 8 =
        (if ctx.checkEcdsa rows[i].bytes rows[b].bytes code c.sigVersion then (1 : BitVec 8)
          else 0) →
      Counters v.mem E a left keys → Middle H S first E true k data cap code [] v.mem →
      Served p lib post v) : Served p lib post u := by
  have fixed := ph.fixed
  have ses := ph.ses
  have room' := fixed.frame.room ses (by decide)
  have linked := ph.linked mid.work
  have spending : Spending p H S first E.checker table tx cache ctx c.sigVersion :=
    spend.spend.later fixed.ses.write ph.stage.work .refl
  have object := spending.object
  have operand := ph.operand lt
  have operand' := ph.operand lt'
  have small := ph.stage.short _ (List.getElem_mem lt)
  have checkerSlot := ph.cell mid.keeps (o := 72#64) (i := 8) (by decide)
    (by simp [EvalCall.cells] : (72#64, 8, E.checker) ∈ E.cells)
  have versionAt := ph.cell mid.keeps (o := 168#64) (i := 4) (by decide)
    (by simp [EvalCall.cells] : (168#64, 4, E.version) ∈ E.cells)
  have method : readLE u.mem E.checker 8 = table := by
    simpa using (object.field mid.work 0 8 (by decide)).trans (by simpa using object.method)
  have entry : readLE u.mem table 8 = checkRule :=
    (mid.work.read (fun x lt => ph.stage.work.old (spend.entryOwn x lt))
      spend.entryAway.reads).trans
      ((ph.stage.work.read spend.entryOwn spend.entryAway.reads).trans spend.entry)
  have known : E.version = 0 ∨ E.version = 1 := by
    rw [spend.versionArg]
    rcases spend.ecdsa with eq | eq <;> rw [eq] <;> simp [versionWord]
  obtain ⟨sp', hsp⟩ : ∃ x, E.sp = x + 176#64 + 224#64 :=
    ⟨E.sp - 224#64 - 176#64, by rw [BitVec.sub_add_cancel, BitVec.sub_add_cancel]⟩
  have frame1 : StackFrame S 61440 224 (sp' + 176#64) :=
    fixed.frame.callee hsp (by decide) (by decide) (by decide)
  have obj : E.sp + 1024#64 = sp' + 176#64 + 1248#64 := by
    rw [hsp, BitVec.add_assoc]
    exact congrArg (sp' + 176#64 + ·) (by decide)
  have range : checkRange (sp' + 176#64) = (E.sp + 18446744073709489952#64, 61664) := by
    refine Prod.ext ?_ rfl
    change sp' + 176#64 - BitVec.ofNat 64 61440 = _
    rw [hsp]
    bv_omega
  obtain ⟨pc, r, f, m0, fs0⟩ := u
  obtain ⟨rfl, top, kept, rfl, df⟩ := site
  dsimp only at *
  have kept' := calleeSaved_all.mp kept
  obtain ⟨-, t, path, call, r7, r6, r2, r1, r8⟩ := walkAsk (f := f) (fs := fs0) linked room' top
    (kept'.2.1.trans frame) pass checkerSlot method entry
    (by simpa using object.read.field 0 8 (by decide)) spend.entryRead (by decide) versionAt known
  have link := call.changes (os := [(18446744073709551608#64, 8)]) .refl (by decide)
  obtain ⟨mid1, same1⟩ := mid.below fixed link (by decide)
  have slots1 := slots.called same1
  have work1 := mid1.work
  rw [List.append_nil] at work1
  rw [hsp] at call
  refine .code path (checkerAt ses frame1 operand small operand' object spend.ecdsa
    (fixed.frame.slot 1024#64 32 (by decide)) (ctx := ctx) (need := 0) (k := k) ?_ (by decide)
    (fun body last digest data cap _ _ hash => ?_)
    (fun body last digest data cap split shape _ => ?_)
    call (path.direction.trans df) r7 (r6.trans (kept'.2.2.2.1.trans sigAt))
    (r2.trans (kept'.1.trans keyAt)) r1 (r8.trans spend.versionArg) work1 mid1.script
    fun v site bit keep work => ?_)
  · rw [range]
    exact SlotsApart.spots (r := (18446744073709489952#64, 61664)) (s := (1024#64, 32)) (by decide)
  · rw [obj]
    exact digestCall sha ses frame1 (obj ▸ fixed.frame.slot 1024#64 32 (by decide)) (by decide)
      spending hash
  · refine verifyCall ses spending.secp secp faithful frame1 shape ?_
    rw [split, List.length_append, List.length_singleton] at small
    omega
  · rw [← hsp] at site
    have keep' : H.Keeps [lowRange E] t.mem v.mem := keep.parts (by
      rw [range]
      exact List.forall_mem_singleton.mpr ⟨_, List.mem_singleton_self _, .offsets (by decide)⟩)
    obtain ⟨mid2, same2⟩ := mid1.called fixed keep' (by rw [List.append_nil]; exact work)
    exact next v ⟨site.pc, site.top, fun j mem => (site.kept j mem).trans (kept j mem), site.tls,
      site.direction⟩ bit (slots1.called same2) mid2

end BtcLean.Impl.ISA.X86.Interpreter.Multi
