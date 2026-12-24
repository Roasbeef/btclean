import BtcLean.Impl.ISA.X86.CheckSigCheckerVerdict
import BtcLean.Impl.ISA.X86.CheckSigLaxDer
import BtcLean.Impl.ISA.X86.CheckSigSecpHeld
import BtcLean.Impl.ISA.X86.CheckSigVerifyBlocks

/-!
  # x86-64 CPubKey::Verify at any stack address

  The function keeps the parsed key and the parsed pair on its own stack.

  Checked claims:
  * The returned bit is the reference ECDSA check with lax DER parsing.
  * Only the stack below the caller changes.
-/

namespace BtcLean.Impl.ISA.X86.CheckSig

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Secp256k1
open Core.SecpParse
open StackBlock (spots)

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {S : Word × Nat}
  {base start m heap : Memory} {sp fs back guard a : Word} {g q : Nat → Word} {u : State}
  {post : State → Prop} {encode : Point → Vector UInt8 64} {sig : Nat → Nat → Vector UInt8 64}
  {key body digest : List UInt8} {rs mine : List (Word × Nat)} {k n : Nat} {ok : Bool}

/-- The frame of the function with the stack below it. -/
def verifyRange (sp : Word) : Word × Nat := (sp - BitVec.ofNat 64 57344, 57520)

/-- What the memory satisfies while the function runs. -/
structure VerifyMemory (p : Permissions) (S : Word × Nat) (fs : Word) (start : Memory)
    (sp guard back : Word) (g : Nat → Word) (m : Memory) : Prop where
  /-- The fixed facts. -/
  session : KeySession p S fs m
  /-- The guard. -/
  canary : readLE m (fs + 40#64) 8 = guard
  /-- The saved registers. -/
  saved : Slots m sp (verifySaved g guard back)
  /-- The bound on the changes. -/
  trail : Changes [verifyRange sp] start m

private theorem slot_eq (o : Word) : sp - 57344#64 + (o + 57344#64) = sp + o := by
  rw [BitVec.add_comm o, ← BitVec.add_assoc, BitVec.sub_add_cancel]

/-- A slot of the frame or of the stack below. -/
private theorem slotPart (o : Word) (n : Nat) (fit : (o + 57344#64).toNat + n ≤ 57520) :
    Part (sp + o, n) (verifyRange sp) := by
  have := Part.at_ (s := verifyRange sp) (o + 57344#64) n fit
  rwa [show (verifyRange sp).1 + (o + 57344#64) = sp + o from slot_eq o] at this

/-- Changes below the saved registers. -/
private theorem VerifyMemory.step (h : VerifyMemory p S fs start sp guard back g m)
    (frame : StackFrame S 57344 176 sp) (keep : Changes rs m heap)
    (inside : ∀ r ∈ rs, Part r (sp - BitVec.ofNat 64 57344, 57480)) :
    VerifyMemory p S fs start sp guard back g heap := by
  have low : Part (sp - BitVec.ofNat 64 57344, 57480) (verifyRange sp) := .head (by norm_num)
  obtain ⟨session, canary⟩ := h.session.changes keep fun r mem =>
    ((inside r mem).trans low).trans frame.inside
  have apart : Apart (sp - BitVec.ofNat 64 57344, 57480) (sp + 136#64, 40) := by
    have := Apart.behind (a := sp - 57344#64) (n := 40) (k := 57480) (136#64 + 57344#64)
      (by decide) (by decide)
    rw [show sp - 57344#64 + (136#64 + 57344#64) = sp + 136#64 from slot_eq _] at this
    exact this.symm
  exact ⟨session, canary.trans h.canary, h.saved.changes keep (lo := 136) (n := 40)
    (Clear.apart (r := (sp + 136#64, 40)) fun r mem => apart.mono (inside r mem))
      (by simp [verifySaved]),
    h.trail.trans (keep.parts fun r mem => ⟨_, List.mem_cons_self, (inside r mem).trans low⟩)⟩

private theorem lowSlot (o : Word) (n : Nat) (fit : (o + 57344#64).toNat + n ≤ 57480) :
    Part (sp + o, n) (sp - BitVec.ofNat 64 57344, 57480) := by
  have := Part.at_ (s := (sp - BitVec.ofNat 64 57344, 57480)) (o + 57344#64) n fit
  rwa [show (sp - BitVec.ofNat 64 57344, 57480).1 + (o + 57344#64) = sp + o from slot_eq o] at this

/-- The return link of a call. -/
private theorem VerifyMemory.link (h : VerifyMemory p S fs start sp guard back g m)
    (frame : StackFrame S 57344 176 sp) {pc site : Word} (call : Calling sp fs q m pc site u) :
    VerifyMemory p S fs start sp guard back g u.mem ∧
      Changes (spots sp [(18446744073709551608#64, 8)]) m u.mem := by
  have link : Changes (spots sp [(18446744073709551608#64, 8)]) m u.mem :=
    call.changes .refl ⟨_, List.mem_cons_self, by decide⟩
  refine ⟨h.step frame link fun r mem => ?_, link⟩
  obtain rfl : r = (sp + 18446744073709551608#64, 8) := by simpa [spots] using mem
  exact lowSlot _ _ (by decide)

/-- The return with the bit in place. -/
private theorem verifyDone {site : Word} (h : VerifyMemory p S fs start sp guard back g u.mem)
    (frame : StackFrame S 57344 176 sp) (user : back.toNat < 2 ^ 47)
    (call : CallSite sp fs q site u)
    (path : site = verifyRule + 208 ∧ (u.regs 0).truncate 32 = (if ok then (1 : BitVec 32) else 0) ∨
      (site = verifyRule + 138 ∨ site = verifyRule + 165) ∧ (u.regs 0).truncate 32 = 0 ∧ ok = false)
    (kept : q 13 = g 13 ∧ q 14 = g 14 ∧ q 15 = g 15)
    (next : ∀ v, CallSite (sp + 176#64) fs g back v →
      (v.regs 0).truncate 8 = (if ok then (1 : BitVec 8) else 0) →
      Changes [verifyRange sp] start v.mem → Served p lib post v) : Served p lib post u := by
  obtain ⟨pc0, r0, f0, m0, fs0⟩ := u
  obtain ⟨pc, top, keep, tls, df⟩ := call
  dsimp only at *
  subst pc tls
  obtain ⟨-, u1, path1, pc1, tls1, mem1, top1, kept1, bit⟩ :=
    verifyBit (p := p) (f := f0) (fs := fs0) h.session.linked path
  obtain ⟨pc1', r1, f1, m1, fs1⟩ := u1
  dsimp only at *
  subst pc1 tls1 mem1
  obtain ⟨-, v, path2, pc2, top2, kept2, tls2, mem2, same⟩ := verifyLeave (f := f1)
    h.session.linked (h.session.room frame (by decide)) (top1.trans top) h.session.tls h.canary
    h.saved user ⟨(kept1 13 (by decide)).trans ((keep 13 (by decide)).trans kept.1),
      (kept1 14 (by decide)).trans ((keep 14 (by decide)).trans kept.2.1),
      (kept1 15 (by decide)).trans ((keep 15 (by decide)).trans kept.2.2)⟩
  refine .code (path1.trans path2) (next v ⟨pc2, top2, kept2, tls2,
    path2.direction.trans (path1.direction.trans df)⟩ ?_ (mem2 ▸ h.trail))
  rw [same]
  exact bit

/-- What the caller of the function expects. -/
private def Verified (p : Permissions) (lib : Library) (post : State → Prop) (start : Memory)
    (fs sp back : Word) (g : Nat → Word) (ok : Bool) : Prop :=
  ∀ v, CallSite (sp + 176#64) fs g back v →
    (v.regs 0).truncate 8 = (if ok then (1 : BitVec 8) else 0) →
    Changes [verifyRange sp] start v.mem → Served p lib post v

/-- The objects of the frame are apart from the stack of a call. -/
private theorem callAway (o : Word) (fit : 49160 ≤ (o - 18446744073709502456#64).toNat ∧
    (o - 18446744073709502456#64).toNat + 64 ≤ 2 ^ 64) :
    Apart (sp + 18446744073709502456#64, 49160) (sp + o, 64) :=
  offsets_apart fit.1 fit.2

/-- The pair lies above the key. -/
private theorem objectsApart : Apart (sp + 64#64, 64) (sp, 64) :=
  Apart.behind (a := sp) (n := 64) (k := 64) 64#64 (by decide) (by decide)

/-- The last call decides the result. -/
private theorem verifyLast (cover : lib.Covers (secpLibrary p encode sig))
    (faithful : Faithful encode sig) (h : VerifyMemory p S fs start sp guard back g u.mem)
    (frame : StackFrame S 57344 176 sp) (user : back.toNat < 2 ^ 47)
    (call : CallSite sp fs q (verifyRule + 187) u) (work : q 3 = sp + 64#64) (obj : q 12 = sp)
    (kept : q 13 = g 13 ∧ q 14 = g 14 ∧ q 15 = g 15)
    (digStack : Part (q 5, 32) S) (digAway : Apart (verifyRange sp) (q 5, 32))
    {point : Point} {r s : Nat} (parsed : parseSec1 key = some point)
    (pair : Der.parseLax body = some (r, s))
    (keyObj : ShaReply.argument u.mem sp 64 = (encode point).toList)
    (sigObj : ShaReply.argument u.mem (sp + 64#64) 64 = (sig r (Ecdsa.normalizeS s)).toList)
    (dig : ShaReply.argument u.mem (q 5) 32 = digest)
    (next : Verified p lib post start fs sp back g (Ecdsa.verifyEncoded false key body digest)) :
    Served p lib post u := by
  obtain ⟨pc0, r0, f0, m0, fs0⟩ := u
  obtain ⟨pc, top, keep, tls, df⟩ := call
  dsimp only at *
  subst pc tls
  have room := h.session.room frame (by decide)
  obtain ⟨-, u1, path1, call1, b7, b6, b2, b1⟩ := verifyPair (f := f0) h.session.linked room top
    ((keep 3 (by decide)).trans work) h.session.secp.slotRead h.session.secp.slot
  rw [keep 5 (by decide)] at b2
  rw [keep 12 (by decide), obj] at b1
  obtain ⟨h1, link⟩ := h.link frame call1
  have below : Part (sp + 18446744073709502456#64, 49160) (verifyRange sp) :=
    slotPart _ _ (by decide)
  have linkPart : Part (sp + 18446744073709551608#64, 8) (verifyRange sp) :=
    slotPart _ _ (by decide)
  have same (a : Word) (n : Nat) (away : Apart (sp + 18446744073709502456#64, 49160) (a, n)) :
      Clear (spots sp [(18446744073709551608#64, 8)]) a n :=
    Clear.apart (r := (a, n)) fun r mem => by
      obtain rfl : r = (sp + 18446744073709551608#64, 8) := by simpa [spots] using mem
      exact away.mono (.offsets (by decide))
  have keyAway : Apart (sp + 18446744073709502456#64, 49160) (sp, 64) := by
    have := callAway (sp := sp) 0#64 (by decide)
    rwa [BitVec.add_zero] at this
  have sigAway := callAway (sp := sp) 64#64 (by decide)
  have keyPart : Part (sp, 64) S := by
    have := frame.slot 0#64 64 (by decide)
    rwa [BitVec.add_zero] at this
  have keyObj1 := (link.argument (same _ _ keyAway)).trans keyObj
  have sigObj1 := (link.argument (same _ _ sigAway)).trans sigObj
  have dig1 := (link.argument (same _ _ (digAway.mono below))).trans dig
  have small := Der.parseLax_lt pair
  have low := Ecdsa.normalizeS_le small.2.le
  refine .code path1 (call1.secp (k := .verify) cover h1.session.secp room (by decide)
    (path1.direction.trans df) (by decide) b7 ?_ fun v site effect => ?_)
  · simp only [SecpService.needs, b6, b2, b1]
    exact ⟨span_part h.session.read (frame.slot 64 64 (by decide)) (by norm_num),
      call1.clearOfCall sigAway, span_part h.session.read digStack (by norm_num),
      call1.clearOfCall (digAway.mono below), span_part h.session.read keyPart (by norm_num),
      call1.clearOfCall keyAway, key, point, r, Ecdsa.normalizeS s, parsed, small.1, low,
      keyObj1, sigObj1⟩
  · obtain ⟨change, point2, a, b, code, status, result⟩ := effect
    rw [call1.secpScratch] at change
    rw [b1, b6, b2, keyObj1, sigObj1, dig1] at result
    have full := result
    obtain ⟨⟨key2, parsed2⟩, a_lt, b_low, points, pairs, -, -⟩ := result
    obtain rfl := faithful.2.1 _ _ (parseSec1_onCurve parsed) (parseSec1_onCurve parsed2) points
    obtain ⟨rfl, rfl⟩ := faithful.2.2 _ _ _ _ small.1 (low.trans_lt (by decide)) a_lt
      (b_low.trans_lt (by decide)) pairs
    rw [full.agrees parsed pair] at status
    have h2 := h1.step frame change fun r mem => by
      obtain rfl := List.mem_singleton.mp mem
      exact lowSlot _ _ (by decide)
    refine verifyDone h2 frame user site (.inl ⟨rfl, ?_⟩)
      ⟨(keep 13 (by decide)).trans kept.1, (keep 14 (by decide)).trans kept.2.1,
        (keep 15 (by decide)).trans kept.2.2⟩ next
    rw [status]
    split <;> rfl

/-- The pair is normalized before the last call. -/
private theorem verifyMiddle (cover : lib.Covers (secpLibrary p encode sig))
    (faithful : Faithful encode sig) (h : VerifyMemory p S fs start sp guard back g u.mem)
    (frame : StackFrame S 57344 176 sp) (user : back.toNat < 2 ^ 47)
    (call : CallSite sp fs q (verifyRule + 165) u) (good : (u.regs 0).truncate 32 = 1)
    (work : q 3 = sp + 64#64) (obj : q 12 = sp)
    (kept : q 13 = g 13 ∧ q 14 = g 14 ∧ q 15 = g 15)
    (digStack : Part (q 5, 32) S) (digAway : Apart (verifyRange sp) (q 5, 32))
    {point : Point} {r s : Nat} (parsed : parseSec1 key = some point)
    (pair : Der.parseLax body = some (r, s))
    (keyObj : ShaReply.argument u.mem sp 64 = (encode point).toList)
    (sigObj : ShaReply.argument u.mem (sp + 64#64) 64 = (sig r s).toList)
    (dig : ShaReply.argument u.mem (q 5) 32 = digest)
    (next : Verified p lib post start fs sp back g (Ecdsa.verifyEncoded false key body digest)) :
    Served p lib post u := by
  obtain ⟨pc0, r0, f0, m0, fs0⟩ := u
  obtain ⟨pc, top, keep, tls, df⟩ := call
  dsimp only at *
  subst pc tls
  have room := h.session.room frame (by decide)
  obtain ⟨-, u1, path1, call1, b7, b6, b2⟩ := verifyNormalize (f := f0) h.session.linked room top
    good ((keep 3 (by decide)).trans work) h.session.secp.slotRead h.session.secp.slot
  obtain ⟨h1, link⟩ := h.link frame call1
  have below : Part (sp + 18446744073709502456#64, 49160) (verifyRange sp) :=
    slotPart _ _ (by decide)
  have linkPart (r) (mem : r ∈ spots sp [(18446744073709551608#64, 8)]) :
      Part r (sp + 18446744073709502456#64, 49160) := by
    obtain rfl : r = (sp + 18446744073709551608#64, 8) := by simpa [spots] using mem
    exact .offsets (by decide)
  have keyAway : Apart (sp + 18446744073709502456#64, 49160) (sp, 64) := by
    have := callAway (sp := sp) 0#64 (by decide)
    rwa [BitVec.add_zero] at this
  have sigAway := callAway (sp := sp) 64#64 (by decide)
  have sigPart := frame.slot 64 64 (by decide)
  have sigObj1 := (link.argument (Clear.apart (r := (sp + 64#64, 64)) fun r mem =>
    sigAway.mono (linkPart r mem))).trans sigObj
  have small := Der.parseLax_lt pair
  refine .code path1 (call1.secp (k := .normalize) cover h1.session.secp room (by decide)
    (path1.direction.trans df) (by decide) b7 ?_ fun v site effect => ?_)
  · simp only [SecpService.needs, b6, b2]
    exact ⟨span_part h.session.write sigPart (by norm_num),
      span_part h.session.read sigPart (by norm_num), call1.clearOfCall sigAway, trivial,
      r, s, small.1, small.2, sigObj1⟩
  · obtain ⟨change, code, status, a, b, result⟩ := effect
    rw [call1.secpScratch, b6] at change
    rw [b6, sigObj1] at result
    obtain ⟨rfl, rfl⟩ := faithful.2.2 _ _ _ _ small.1 small.2 result.1 result.2.1 result.2.2.1
    have h2 := h1.step frame change fun r mem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl <;> exact lowSlot _ _ (by decide)
    have both : Changes [(sp + 18446744073709502456#64, 49160), (sp + 64#64, 64)] m0 v.mem :=
      (link.parts fun r mem => ⟨_, List.mem_cons_self, linkPart r mem⟩).trans
        (change.parts fun r mem => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
          rcases mem with rfl | rfl
          · exact ⟨_, List.mem_cons_self, .head (by decide)⟩
          · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, .refl⟩)
    have clear (a : Word) (n : Nat)
        (one : Apart (sp + 18446744073709502456#64, 49160) (a, n))
        (two : Apart (sp + 64#64, 64) (a, n)) :
        Clear [(sp + 18446744073709502456#64, 49160), (sp + 64#64, 64)] a n :=
      Clear.apart (r := (a, n)) fun r mem => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
        rcases mem with rfl | rfl
        · exact one
        · exact two
    have five := keep 5 (by decide)
    refine verifyLast cover faithful h2 frame user site ((keep 3 (by decide)).trans work)
      ((keep 12 (by decide)).trans obj) ⟨(keep 13 (by decide)).trans kept.1,
        (keep 14 (by decide)).trans kept.2.1, (keep 15 (by decide)).trans kept.2.2⟩
      (five ▸ digStack) (five ▸ digAway) parsed pair
      ((both.argument (a := sp) (len := 64)
        (clear _ _ keyAway objectsApart)).trans keyObj) result.2.2.2.2 ?_ next
    rw [five]
    exact (both.argument (clear _ _ (digAway.mono below)
      (digAway.mono (slotPart _ _ (by decide))))).trans dig

/-- The signature is parsed after the key. -/
private theorem verifySecond (cover : lib.Covers (secpLibrary p encode sig))
    (faithful : Faithful encode sig) (h : VerifyMemory p S fs start sp guard back g u.mem)
    (frame : StackFrame S 57344 176 sp) (user : back.toNat < 2 ^ 47)
    (call : CallSite sp fs q (verifyRule + 138) u) (good : (u.regs 0).truncate 32 = 1)
    (obj : q 12 = sp) (kept : q 13 = g 13 ∧ q 14 = g 14 ∧ q 15 = g 15)
    (digStack : Part (q 5, 32) S) (digAway : Apart (verifyRange sp) (q 5, 32))
    (vecStack : Part (q 3, 16) S) (first : readLE u.mem (q 3) 8 = a)
    (last : readLE u.mem (q 3 + 8#64) 8 = a + word body.length) (bound : body.length ≤ 520)
    (read : UserSpan p.readable a body.length) (away : Apart S (a, body.length))
    (bytes : Eval.PubKey.FieldAt u.mem a body)
    {point : Point} (parsed : parseSec1 key = some point)
    (keyObj : ShaReply.argument u.mem sp 64 = (encode point).toList)
    (dig : ShaReply.argument u.mem (q 5) 32 = digest)
    (next : Verified p lib post start fs sp back g (Ecdsa.verifyEncoded false key body digest)) :
    Served p lib post u := by
  obtain ⟨pc0, r0, f0, m0, fs0⟩ := u
  obtain ⟨pc, top, keep, tls, df⟩ := call
  dsimp only at *
  subst pc tls
  have room := h.session.room frame (by decide)
  obtain ⟨-, u1, path1, call1, b7, b6, b2⟩ := verifyKey (f := f0) h.session.linked room top
    good (keep 3 (by decide)) (span_part h.session.read vecStack (by norm_num)) first last
  obtain ⟨h1, link⟩ := h.link frame call1
  have inner : StackFrame S 53248 128 (sp - 128#64) :=
    frame.callee (BitVec.sub_add_cancel sp 128#64).symm (by decide) (by decide) (by decide)
  have range : laxRange (sp - 128#64) = (sp + 18446744073709498240#64, 53376) := by
    rw [laxRange, BitVec.sub_sub, BitVec.sub_eq_add_neg]
    exact congrArg (fun x : Word => (sp + x, 53376)) (by decide)
  have sigAway : Apart (sp + 18446744073709498240#64, 53376) (sp + 64#64, 64) :=
    offsets_apart (by decide) (by decide)
  have keyAway : Apart (sp + 18446744073709498240#64, 53376) (sp, 64) := by
    have : Apart (sp + 18446744073709498240#64, 53376) (sp + 0#64, 64) :=
      offsets_apart (by decide) (by decide)
    rwa [BitVec.add_zero] at this
  have linkPart (r) (mem : r ∈ spots sp [(18446744073709551608#64, 8)]) :
      Part r (sp + 18446744073709498240#64, 53376) := by
    obtain rfl : r = (sp + 18446744073709551608#64, 8) := by simpa [spots] using mem
    exact .offsets (by decide)
  have below : Part (sp + 18446744073709498240#64, 53376) (verifyRange sp) :=
    slotPart _ _ (by decide)
  have bytes1 : Eval.PubKey.FieldAt u1.mem a body := fun j hj =>
    (link.byte (Clear.apart (r := (a, body.length)) fun r mem =>
      away.mono (((linkPart r mem).trans below).trans frame.inside)) hj).trans (bytes j hj)
  refine .code path1 (parseLax (sp := sp - 128#64) cover h1.session inner
    (by rwa [BitVec.sub_add_cancel]) (path1.direction.trans df) (by decide) b7 b6
    (by rw [b2, BitVec.add_comm, BitVec.add_sub_cancel]) bound (frame.slot 64 64 (by decide))
    (by rw [range]; exact sigAway) read away bytes1 fun v site change answer => ?_)
  rw [BitVec.sub_add_cancel] at site
  rw [range] at change
  have h2 := h1.step frame change fun r mem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl <;> exact lowSlot _ _ (by decide)
  have three (j : Nat) (ne : j ≠ 3) (mem : j ∈ calleeSaved) :
      (fun j => if j = 3 then sp + 64#64 else r0 j) j = q j := by
    simpa [ne] using keep j mem
  unfold LaxAnswer at answer
  cases pair : Der.parseLax body with
  | none =>
    rw [pair] at answer
    have bad : Ecdsa.verifyEncoded false key body digest = false :=
      Spend.verifyEncoded_of_failed_parse (.inr (by rw [Spend.signatureParses, pair]))
    rw [bad] at next
    exact verifyDone h2 frame user site (.inr ⟨.inr rfl, answer, rfl⟩)
      ⟨(three 13 (by decide) (by decide)).trans kept.1,
        (three 14 (by decide) (by decide)).trans kept.2.1,
        (three 15 (by decide) (by decide)).trans kept.2.2⟩ next
  | some value =>
    obtain ⟨r, s⟩ := value
    rw [pair] at answer
    have both : Changes [(sp + 18446744073709498240#64, 53376), (sp + 64#64, 64)] m0 v.mem :=
      (link.parts fun r mem => ⟨_, List.mem_cons_self, linkPart r mem⟩).trans change
    have clear (a : Word) (n : Nat)
        (one : Apart (sp + 18446744073709498240#64, 53376) (a, n))
        (two : Apart (sp + 64#64, 64) (a, n)) :
        Clear [(sp + 18446744073709498240#64, 53376), (sp + 64#64, 64)] a n :=
      Clear.apart (r := (a, n)) fun r mem => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
        rcases mem with rfl | rfl
        · exact one
        · exact two
    have five : (if 5 = 3 then sp + 64#64 else r0 5) = q 5 := three 5 (by decide) (by decide)
    refine verifyMiddle cover faithful h2 frame user site answer.1 rfl
      ((three 12 (by decide) (by decide)).trans obj)
      ⟨(three 13 (by decide) (by decide)).trans kept.1,
        (three 14 (by decide) (by decide)).trans kept.2.1,
        (three 15 (by decide) (by decide)).trans kept.2.2⟩
      (five ▸ digStack) (five ▸ digAway) parsed pair
      ((both.argument (a := sp) (len := 64)
        (clear _ _ keyAway objectsApart)).trans keyObj) answer.2 ?_ next
    rw [five]
    exact (both.argument (clear _ _ (digAway.mono below)
      (digAway.mono (slotPart _ _ (by decide))))).trans dig

/-- The tag of a key with a supported shape. -/
private theorem keyTag {tag : UInt8} {rest : List UInt8} (shape : Spend.HasKeyShape (tag :: rest)) :
    KeyTag (tag.toBitVec.zeroExtend 64) (word (tag :: rest).length) := by
  rw [Spend.HasKeyShape, Spend.keySize] at shape
  rw [shape]
  split
  · rename_i h
    rcases h with rfl | rfl <;> simp [KeyTag, word]
  · split
    · rename_i h
      rcases h with rfl | rfl | rfl <;> simp [KeyTag, word]
    · rename_i one two
      rw [ite_eq_right one, ite_eq_right two] at shape
      simp at shape

/-- No key with a supported shape is longer than 65 bytes. -/
private theorem keyShort (shape : Spend.HasKeyShape key) : key.length ≤ 65 := by
  cases key with
  | nil => exact Nat.zero_le _
  | cons tag rest =>
    rw [Spend.HasKeyShape, Spend.keySize] at shape
    split_ifs at shape <;> omega

/-- The verifier of the checker, at any stack address. -/
theorem verifyCall (ses : Session p H lib S base fs) (held : SecpHeld p H S base)
    (cover : lib.Covers (secpLibrary p encode sig)) (faithful : Faithful encode sig)
    (frame : StackFrame S 61440 224 (sp + 176#64)) (shape : Spend.HasKeyShape key)
    (bound : body.length ≤ 520) :
    VerifyCall p H lib post S base k fs (sp + 176#64) mine key digest body
      (Ecdsa.verifyEncoded false key body digest) := by
  intro u m a q call df a7 a6 a2 keyBytes dig short work next
  have inner : StackFrame S 57344 176 sp :=
    frame.callee rfl (by decide) (by decide) (by decide)
  have session := held.session ses work
  have room := session.room inner (by decide)
  have plus (o : Word) : sp + 176#64 + o = sp + (176#64 + o) := BitVec.add_assoc ..
  rw [plus] at a7 a6 a2 keyBytes dig
  simp only [BitVec.reduceAdd] at a7 a6 a2 keyBytes dig
  obtain ⟨-, first, last, -, contents⟩ := short
  rw [plus] at first last
  simp only [BitVec.reduceAdd] at first last
  have at_ : sp + 176#64 - 8 = sp + 168#64 := by
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    exact congrArg (sp + ·) (by decide)
  have link := call.link
  have top := call.top
  rw [top, at_] at link
  rw [at_] at top
  have pc := call.pc
  have tls := call.tls
  have kept := call.kept
  have small : key.length ≤ 65 := keyShort shape
  have keyStack : Part (sp + 256#64, key.length) S := by
    have := (Part.head (a := sp + 176#64 + 80#64) (n := 65) small).trans
      (frame.slot 80#64 65 (by decide))
    rwa [plus] at this
  have digStack : Part (sp + 224#64, 32) S := by
    have := frame.slot 48#64 32 (by decide)
    rwa [plus] at this
  have vecStack : Part (sp + 192#64, 16) S := by
    have := frame.slot 16#64 16 (by decide)
    rwa [plus] at this
  have above (o : Word) (n : Nat) (one : 57520 ≤ (o + 57344#64).toNat)
      (two : (o + 57344#64).toNat + n ≤ 2 ^ 64) : Apart (verifyRange sp) (sp + o, n) := by
    have := Apart.behind (a := sp - 57344#64) (n := n) (k := 57520) (o + 57344#64) one two
    rw [slot_eq] at this
    exact this.symm
  have keyAway : Apart (verifyRange sp) (sp + 256#64, key.length) :=
    (above _ 65 (by decide) (by decide)).mono_right (.head small)
  have digAway := above 224#64 32 (by decide) (by decide)
  have vecAway := above 192#64 16 (by decide) (by decide)
  have done (ok : Bool) (eq : Ecdsa.verifyEncoded false key body digest = ok) :
      Verified p lib post u.mem fs sp (checkRule + 432) q ok := by
    intro v site bit change
    have part : Part (verifyRange sp) (sp + 176#64 - 61440#64, 61440) := by
      have := Part.at_ (s := (sp + 176#64 - 61440#64, 61440)) 3920#64 57520 (by norm_num)
      rwa [show (sp + 176#64 - 61440#64, 61440).1 + 3920#64 = sp - BitVec.ofNat 64 57344 by
        change sp + 176#64 - 61440#64 + 3920#64 = sp - 57344#64
        simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
        exact congrArg (sp + ·) (by decide)] at this
    have inS (r) (mem : r ∈ [verifyRange sp]) : Part r S :=
      List.mem_singleton.mp mem ▸ inner.inside
    refine next v site (eq ▸ bit) ?_ (work.changes change fun r mem =>
      ⟨S, List.mem_cons_self, inS r mem⟩)
    exact (Heap.Keeps.changes change fun r mem => work.owned
      ⟨S, List.mem_cons_self, inS r mem⟩).parts fun r mem =>
        ⟨_, List.mem_cons_self, List.mem_singleton.mp mem ▸ part⟩
  have blockAway : Apart S (a, body.length) :=
    (work.away _ List.mem_cons_self).symm.mono_right (.head (Nat.le_succ _))
  have blockRead : UserSpan p.readable a body.length :=
    ses.readable work (r := (a, body.length))
      ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, .head (Nat.le_succ _)⟩ (by omega)
  obtain ⟨pc0, r0, f0, m0, fs0⟩ := u
  dsimp only at *
  rw [show (coreAMD64PubKeyVerifyBase : Word) = verifyRule + 0 from (BitVec.add_zero _).symm] at pc
  subst pc tls
  obtain ⟨tag, rest, rfl⟩ : ∃ tag rest, key = tag :: rest := by
    cases key with
    | nil => exact absurd shape (by simp [Spend.HasKeyShape])
    | cons tag rest => exact ⟨tag, rest, rfl⟩
  have size : (word (tag :: rest).length).toNat = (tag :: rest).length := by
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have head : readLE m0 (r0 7) 1 = tag.toBitVec.zeroExtend 64 := by
    have : (ShaReply.argument m0 (sp + 256#64) (word (tag :: rest).length))[0]? = some tag := by
      rw [keyBytes]
      rfl
    rw [a7, ← UInt8.toBitVec_inj.mpr (Option.some.inj ((List.getElem?_eq_getElem (by
      rw [ShaReply.argument, List.length_ofFn, size]
      exact Nat.succ_pos _)).symm.trans this))]
    simp [ShaReply.argument, readLE]
  obtain ⟨-, u1, path1, low, call1, b7, b6, b2, b1, keep1, saved1⟩ :=
    verifyEnter (f := f0) session.linked room top kept ses.tls
      (ses.away.mono inner.inside).reads rfl link session.secp.slotRead
      (held.slotAway.mono inner.inside).reads session.secp.slot
      (a7 ▸ span_part ses.read ((Part.head (by simp)).trans keyStack) (by norm_num))
      (a7 ▸ (keyAway.mono_right (.head (by simp))).reads) (head ▸ keyTag shape)
  have slots (r) (mem : r ∈ spots sp [(136#64, 32)]) : Part r (sp + 136#64, 32) := by
    obtain rfl : r = (sp + 136#64, 32) := by simpa [spots] using mem
    exact .refl
  obtain ⟨session1, canary1⟩ := session.changes keep1 fun r mem =>
    (slots r mem).trans (inner.slot 136 32 (by decide))
  have h1 : VerifyMemory p S fs0 m0 sp (readLE m0 (fs0 + 40#64) 8) (checkRule + 432) q low :=
    ⟨session1, canary1, saved1, keep1.parts fun r mem =>
      ⟨_, List.mem_cons_self, (slots r mem).trans (slotPart _ _ (by decide))⟩⟩
  obtain ⟨h2, -⟩ := h1.link inner call1
  have callPart : Part (sp + 18446744073709502456#64, 49160) (verifyRange sp) :=
    slotPart _ _ (by decide)
  have objAway : Apart (sp + 18446744073709502456#64, 49160) (sp, 64) := by
    have := callAway (sp := sp) 0#64 (by decide)
    rwa [BitVec.add_zero] at this
  have objPart : Part (sp, 64) (verifyRange sp) := by
    have := slotPart (sp := sp) 0#64 64 (by decide)
    rwa [BitVec.add_zero] at this
  have outside (a : Word) (n : Nat) (away : Apart (verifyRange sp) (a, n)) :
      Clear [verifyRange sp] a n := .single away.reads
  have keyBytes2 : ShaReply.argument u1.mem (sp + 256#64) (word (tag :: rest).length) =
      tag :: rest :=
    (h2.trail.argument (outside _ _ (by rw [size]; exact keyAway))).trans keyBytes
  refine .code path1 (call1.secp (k := .key) cover h2.session.secp room (by decide)
    (path1.direction.trans df) (by decide) b7 ?_ fun v site effect => ?_)
  · simp only [SecpService.needs, b6, b2, b1, a7, size]
    exact ⟨span_part ses.write (objPart.trans inner.inside) (by norm_num),
      call1.clearOfCall objAway, span_part ses.read keyStack (lt_of_le_of_lt small (by decide)),
      call1.clearOfCall (keyAway.mono callPart), (keyAway.mono objPart).reads⟩
  · obtain ⟨change, code, status, result⟩ := effect
    rw [call1.secpScratch, b6] at change
    rw [b6, b2, b1, a7, keyBytes2] at result
    have h3 := h2.step inner change fun r mem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl
      · exact lowSlot _ _ (by decide)
      · have := lowSlot (sp := sp) 0#64 64 (by decide)
        rwa [BitVec.add_zero] at this
    cases parsed : parseSec1 (tag :: rest) with
    | none =>
      rw [result.zero_iff.mpr parsed] at status
      exact verifyDone h3 inner (by decide) site (.inr ⟨.inl rfl, status, rfl⟩) ⟨rfl, rfl, rfl⟩
        (done false (Spend.verifyEncoded_of_failed_parse (.inl (by
          rw [Spend.keyParses, parsed]; rfl))))
    | some point =>
      obtain ⟨rfl, object⟩ := result
      rw [keyOutput, parsed] at object
      rw [keyCode, Spend.keyParses, parsed] at status
      have firstAway : Apart (verifyRange sp) (sp + 192#64, 8) :=
        vecAway.mono_right (.head (by decide))
      have lastAway : Apart (verifyRange sp) (sp + 200#64, 8) :=
        above _ _ (by decide) (by decide)
      have bodyAway : Apart (verifyRange sp) (a, body.length) := blockAway.mono inner.inside
      have eight : sp + 192#64 + 8#64 = sp + 200#64 := by
        rw [BitVec.add_assoc]
        rfl
      refine verifySecond cover faithful h3 inner (by decide) site status rfl ⟨rfl, rfl, rfl⟩
        (by rw [verifyHeld, a6]; exact digStack) (by rw [verifyHeld, a6]; exact digAway)
        (by rw [verifyHeld, a2]; exact vecStack)
        (by rw [verifyHeld, a2]; exact (h3.trail.read (outside _ _ firstAway)).trans first)
        (by rw [verifyHeld, a2, eight]; exact (h3.trail.read (outside _ _ lastAway)).trans last)
        bound blockRead blockAway ?_ parsed object ?_ (done _ rfl)
      · exact fun j hj => (h3.trail.byte (outside _ _ bodyAway) hj).trans
          (byteField contents j hj)
      · rw [verifyHeld, a6]
        exact (h3.trail.argument (len := 32) (outside _ _ digAway)).trans dig

end BtcLean.Impl.ISA.X86.CheckSig
