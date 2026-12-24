import BtcLean.Impl.ISA.Core.SecpLaxResult
import BtcLean.Impl.ISA.X86.CheckSigKeySession
import BtcLean.Impl.ISA.X86.CheckSigLaxBlocks
import BtcLean.Impl.ISA.X86.CheckSigOffsets
import BtcLean.Impl.ISA.X86.EvalPubKeyLaxFill
import BtcLean.Impl.ISA.X86.EvalPubKeyLaxHeaders
import BtcLean.Impl.ISA.X86.SecpCall

/-!
  # The x86-64 lax DER parser on any signature

  The parser reads two integers of a signature of at most 520 bytes and
  converts them with the compact parser of libsecp256k1.

  Checked claims:
  * The return value is one exactly if the reference lax parser accepts.
  * The result object then represents the two reference integers. They
    are both zero if one of them is not below the group order.
  * Only the result object and the stack below the caller change.
-/

namespace BtcLean.Impl.ISA.X86.CheckSig

open BtcLean.Impl.Btcd.RiscV (Word Memory readByte readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Secp256k1
open Core.SecpParse
open Eval.PubKey (cleared cleared_bytes FieldAt SlotAligned firstWidth laxFill rejectHeaders)
open StackBlock (spots)

variable {p : Permissions} {lib : Library} {S : Word × Nat} {start m heap : Memory}
  {sp fs back guard obj data : Word} {g q : Nat → Word} {u : State} {post : State → Prop}
  {encode : Point → Vector UInt8 64} {sig : Nat → Nat → Vector UInt8 64} {body : List UInt8}
  {rs : List (Word × Nat)} {k : Nat}

/-- What the parser returns for the signature `body`. -/
def LaxAnswer (sig : Nat → Nat → Vector UInt8 64) (body : List UInt8) (obj : Word) (v : State) :
    Prop :=
  match Der.parseLax body with
  | none => (v.regs 0).truncate 32 = 0
  | some (a, b) => (v.regs 0).truncate 32 = 1 ∧
      ShaReply.argument v.mem obj 64 = (sig a b).toList

/-- The parser's frame with the stack below it. -/
def laxRange (sp : Word) : Word × Nat := (sp - BitVec.ofNat 64 53248, 53376)

/-- What the memory satisfies while the parser runs. -/
structure LaxMemory (p : Permissions) (S : Word × Nat) (fs : Word) (start : Memory)
    (sp obj guard back : Word) (g : Nat → Word) (m : Memory) : Prop where
  /-- The fixed facts. -/
  session : KeySession p S fs m
  /-- The guard. -/
  canary : readLE m (fs + 40#64) 8 = guard
  /-- The saved registers. -/
  saved : Slots m sp (laxSaved g guard back)
  /-- The bound on the changes. -/
  trail : Changes [laxRange sp, (obj, 64)] start m

/-- Changes of the pair, the lower stack and the result object. -/
private theorem LaxMemory.step (h : LaxMemory p S fs start sp obj guard back g m)
    (frame : StackFrame S 53248 128 sp) (objStack : Part (obj, 64) S)
    (objAway : Apart (laxRange sp) (obj, 64)) (keep : Changes rs m heap)
    (inside : ∀ r ∈ rs, Part r (sp - BitVec.ofNat 64 53248, 53312) ∨ Part r (obj, 64)) :
    LaxMemory p S fs start sp obj guard back g heap := by
  have low : Part (sp - BitVec.ofNat 64 53248, 53312) (laxRange sp) := .head (by norm_num)
  obtain ⟨session, canary⟩ := h.session.changes keep fun r mem =>
    (inside r mem).elim (fun part => (part.trans low).trans frame.inside) fun part =>
      part.trans objStack
  have slot : Part (sp + 72#64, 56) (laxRange sp) := by
    have := Part.at_ (s := laxRange sp) 53320#64 56 (by norm_num [laxRange])
    rwa [show (laxRange sp).1 + 53320#64 = sp + 72#64 by
      change sp - 53248#64 + 53320#64 = sp + 72#64
      rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
      exact congrArg (sp + ·) (by decide)] at this
  have apart : Apart (sp - BitVec.ofNat 64 53248, 53312) (sp + 72#64, 56) := by
    have := Apart.behind (a := sp - 53248#64) (n := 56) (k := 53312) 53320#64 (by decide)
      (by decide)
    rw [show sp - 53248#64 + 53320#64 = sp + 72#64 by
      rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
      exact congrArg (sp + ·) (by decide)] at this
    exact this.symm
  refine ⟨session, canary.trans h.canary, h.saved.changes keep (lo := 72) (n := 56)
    (Clear.apart (r := (sp + 72#64, 56)) fun r mem => (inside r mem).elim (apart.mono ·)
      fun part => (objAway.symm.mono part).mono_right slot) (by simp [laxSaved]),
    h.trail.trans (keep.parts fun r mem => ?_)⟩
  exact (inside r mem).elim (fun part => ⟨_, List.mem_cons_self, part.trans low⟩)
    fun part => ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, part⟩

/-- The first word boundary after a right-aligned copy starts. -/
private theorem nextWord (a w : Word) (low : a &&& 15 = 0) :
    (a + w + 8) &&& (-8) = a + w + (8 - (w &&& 7)) := by
  bv_decide

/-- The slot of a right-aligned copy. -/
private theorem slotAligned (aligned : sp.toNat % 16 = 0) (pos : 0 < k) (le : k ≤ 32) :
    SlotAligned sp k ∧ SlotAligned (sp + 32) k := by
  have low (a : Word) (h : a.toNat % 16 = 0) : a &&& 15 = 0 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    exact (Nat.and_two_pow_sub_one_eq_mod a.toNat 4).trans h
  have width : (8 : Word) - (word (32 - k) &&& 7) = word (firstWidth k) := by
    interval_cases k <;> decide
  unfold SlotAligned
  refine ⟨?_, ?_⟩
  · rw [nextWord sp _ (low _ aligned), width]
  · rw [nextWord (sp + 32) _ (low _ ?_), width]
    rw [BitVec.toNat_add, show (32 : Word).toNat = 32 from rfl]
    omega

/-- A range of the frame, from the bottom of the stack to the saved words. -/
private theorem lowSlot (o : Word) (n : Nat) (fit : (o + 53248#64).toNat + n ≤ 53312) :
    Part (sp + o, n) (sp - BitVec.ofNat 64 53248, 53312) := by
  have := Part.at_ (s := (sp - BitVec.ofNat 64 53248, 53312)) (o + 53248#64) n fit
  rwa [show (sp - BitVec.ofNat 64 53248, 53312).1 + (o + 53248#64) = sp + o by
    change sp - 53248#64 + (o + 53248#64) = sp + o
    rw [BitVec.add_comm o, ← BitVec.add_assoc, BitVec.sub_add_cancel]] at this

private theorem lowPart {n : Nat} (le : n ≤ 53312) :
    Part (sp - BitVec.ofNat 64 53248, n) (sp - BitVec.ofNat 64 53248, 53312) := .head le

/-- A slot of the frame. -/
private theorem frameRange_slot (o : Word) (n : Nat) (fit : (o + 53248#64).toNat + n ≤ 53376) :
    Part (sp + o, n) (laxRange sp) := by
  have := Part.at_ (s := laxRange sp) (o + 53248#64) n fit
  rwa [show (laxRange sp).1 + (o + 53248#64) = sp + o by
    change sp - 53248#64 + (o + 53248#64) = sp + o
    rw [BitVec.add_comm o, ← BitVec.add_assoc, BitVec.sub_add_cancel]] at this

/-- One call of the compact parser. -/
private theorem compactCall (cover : lib.Covers (secpLibrary p encode sig))
    (h : LaxMemory p S fs start sp obj guard back g m) (frame : StackFrame S 53248 128 sp)
    (objStack : Part (obj, 64) S) (objAway : Apart (laxRange sp) (obj, 64)) {site : Word}
    (call : Calling sp fs q m coreAMD64SecpParseCompactBase site u)
    (df : u.directionFlag = false) (user : site.toNat < 2 ^ 47)
    (a7 : u.regs 7 = coreAMD64SecpContextBase) (a6 : u.regs 6 = obj) (a2 : u.regs 2 = sp)
    (next : ∀ v code, CallSite sp fs q site v →
      LaxMemory p S fs start sp obj guard back g v.mem →
      ShaReply.argument v.mem sp 64 = ShaReply.argument m sp 64 →
      (v.regs 0).truncate 32 = BitVec.ofNat 32 code →
      CompactResult sig (ShaReply.argument m sp 64) code (ShaReply.argument v.mem obj 64) →
      Served p lib post v) : Served p lib post u := by
  have zero : sp + (0#64 : Word) = sp := BitVec.add_zero sp
  have pairPart : Part (sp, 64) (laxRange sp) := by
    have := (lowSlot (sp := sp) 0#64 64 (by decide)).trans (.head (n := 53376) (by decide))
    rwa [zero] at this
  have link : Changes (spots sp [(18446744073709551608#64, 8)]) m u.mem :=
    call.changes .refl ⟨_, List.mem_cons_self, by decide⟩
  have h1 := h.step frame objStack objAway link fun r mem => by
    obtain rfl : r = (sp + 18446744073709551608#64, 8) := by simpa [spots] using mem
    exact .inl (lowSlot _ _ (by decide))
  have room := h.session.room frame (by decide)
  have callPart : Part (sp + 18446744073709502456#64, 49160) (laxRange sp) :=
    (lowSlot _ _ (by decide)).trans (.head (by decide))
  have pairAway : Apart (sp + 18446744073709502456#64, 49160) (sp, 64) := by
    have := offsets_apart (sp := sp) (a := 18446744073709502456#64) (b := 0#64) (i := 49160)
      (j := 64) (by decide) (by decide)
    rwa [zero] at this
  have same : ShaReply.argument u.mem sp 64 = ShaReply.argument m sp 64 := by
    refine link.argument ?_
    have := StackBlock.clearSpot (os := [(18446744073709551608#64, 8)]) sp 0#64 64 (by decide)
    rwa [zero] at this
  refine call.secp (k := .compact) cover h1.session.secp room (by decide) df user a7 ?_
    fun v site2 effect => ?_
  · simp only [SecpService.needs, a6, a2]
    exact ⟨span_part h.session.write objStack (by norm_num),
      call.clearOfCall (objAway.mono callPart),
      span_part h.session.read (pairPart.trans frame.inside) (by norm_num),
      call.clearOfCall pairAway, (objAway.mono pairPart).symm.reads⟩
  · obtain ⟨keep, code, status, result⟩ := effect
    rw [call.secpScratch, a6] at keep
    rw [a2, a6, same] at result
    have h2 := h1.step frame objStack objAway keep fun r mem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl
      · exact .inl (lowSlot _ _ (by decide))
      · exact .inr .refl
    refine next v code site2 h2 ((keep.argument ?_).trans same) status result
    refine Clear.apart (r := (sp, 64)) fun r mem => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact pairAway.mono (.head (by decide))
    · exact (objAway.mono pairPart).symm

/-- The epilogue with the complete record. -/
private theorem laxDone (h : LaxMemory p S fs start sp obj guard back g u.mem)
    (frame : StackFrame S 53248 128 sp) (user : back.toNat < 2 ^ 47)
    (pc : u.pc = laxRule + 416) (tls : u.fsBase = fs) (top : u.regs 4 = sp)
    (df : u.directionFlag = false) (kept : u.regs 14 = g 14 ∧ u.regs 15 = g 15)
    (answer : LaxAnswer sig body obj u)
    (next : ∀ v, CallSite (sp + 128#64) fs g back v →
      Changes [laxRange sp, (obj, 64)] start v.mem → LaxAnswer sig body obj v →
      Served p lib post v) : Served p lib post u := by
  obtain ⟨pc0, r0, f0, m0, fs0⟩ := u
  dsimp only at *
  subst pc tls
  obtain ⟨-, v, path, pc1, top1, kept1, tls1, mem1, same⟩ := laxLeave (f := f0) h.session.linked
    (h.session.room frame (by decide)) top h.session.tls h.canary h.saved user kept
  refine .code path (next v ⟨pc1, top1, kept1, tls1, path.direction.trans df⟩ (mem1 ▸ h.trail) ?_)
  unfold LaxAnswer at answer ⊢
  rw [mem1, same]
  exact answer

/-- The bytes of a cleared pair. -/
private theorem cleared_zero (m : Memory) (sp : Word) :
    ShaReply.argument (cleared m sp) sp 64 = Core.SecpParse.zero :=
  ShaReply.reads rfl (by decide) (cleared_bytes m sp)

/-- Zeros give the represented pair of zeros. -/
private theorem compact_zeros {code : Nat} {output : List UInt8}
    (h : CompactResult sig Core.SecpParse.zero code output) :
    code = 1 ∧ output = (sig 0 0).toList := by
  have lo : natOfBytes (Core.SecpParse.zero.take 32) = 0 := by decide +kernel
  have hi : natOfBytes (Core.SecpParse.zero.drop 32) = 0 := by decide +kernel
  have pos : 0 < groupOrder := by decide
  obtain ⟨-, rfl, rfl⟩ := h
  simp [compactOutput, compactCode, lo, hi, pos]

/-- The path with cleared slots. -/
private theorem laxZero (cover : lib.Covers (secpLibrary p encode sig))
    (h : LaxMemory p S fs start sp obj guard back g u.mem) (frame : StackFrame S 53248 128 sp)
    (objStack : Part (obj, 64) S) (objAway : Apart (laxRange sp) (obj, 64))
    (user : back.toNat < 2 ^ 47) (tls : u.fsBase = fs) (top : u.regs 4 = sp)
    (df : u.directionFlag = false) (pair : u.regs 13 = sp) (result : u.regs 12 = obj)
    (kept : u.regs 14 = g 14 ∧ u.regs 15 = g 15)
    (path : u.pc = laxRule + 367 ∨ (u.pc = laxRule + 848 ∧ u.regs 1 = 1) ∨
      (u.pc = laxRule + 782 ∧ (u.regs 0).truncate 32 = 0))
    (parsed : Der.parseLax body = some (0, 0))
    (next : ∀ v, CallSite (sp + 128#64) fs g back v →
      Changes [laxRange sp, (obj, 64)] start v.mem → LaxAnswer sig body obj v →
      Served p lib post v) : Served p lib post u := by
  obtain ⟨pc0, r0, f0, m0, fs0⟩ := u
  dsimp only at *
  subst tls
  obtain ⟨-, u1, path1, call1, b7, b6, b2⟩ := laxReset (f := f0) h.session.linked
    (h.session.room frame (by decide)) top pair result path h.session.secp.slotRead
    h.session.secp.slot
  have clear : Changes (spots sp [(0, 64)]) m0 (cleared m0 sp) := by
    unfold cleared
    spot_changes
  have h1 := h.step frame objStack objAway clear fun r mem => by
    obtain rfl : r = (sp + 0, 64) := by simpa [spots] using mem
    exact .inl (lowSlot _ _ (by decide))
  refine .code path1 (compactCall cover h1 frame objStack objAway call1
    (path1.direction.trans df) (by decide) b7 b6 b2 fun u2 code site2 h2 _ status reply => ?_)
  rw [cleared_zero] at reply
  obtain ⟨-, object⟩ := compact_zeros reply
  obtain ⟨pc2, r2, f2, m2, fs2⟩ := u2
  obtain ⟨pc3, top3, kept3, tls3, df3⟩ := site2
  dsimp only at *
  subst tls3
  obtain ⟨-, u3, path3, pc4, tls4, mem4, top4, kept4, one⟩ :=
    laxFinish (p := p) (f := f2) (fs := fs2) h2.session.linked (.inl pc3)
  refine .code path3 (laxDone (mem4 ▸ h2) frame user pc4 tls4 (top4.trans top3)
    (path3.direction.trans df3) ⟨(kept4 14 (by decide)).trans ((kept3 14 (by decide)).trans kept.1),
      (kept4 15 (by decide)).trans ((kept3 15 (by decide)).trans kept.2)⟩ ?_ next)
  unfold LaxAnswer
  rw [parsed]
  exact ⟨by rw [one]; rfl, by rw [mem4]; exact object⟩

/-- An integer with more than 32 significant digits resets both. -/
private theorem wide_zero {a b : List UInt8} {x y : Nat} (pair : LaxFields body a b x y)
    (wide : ¬(a.length ≤ 32 ∧ b.length ≤ 32)) : Der.parseLax body = some (0, 0) := by
  have over : ¬(natOfBytes a < groupOrder ∧ natOfBytes b < groupOrder) := fun small => by
    have left := kept_width_of_head pair.left b
    have right := kept_width_of_head pair.right a
    rw [keptDigits, ite_eq_left small] at left
    rw [keptDigits, ite_eq_left ⟨small.2, small.1⟩] at right
    exact wide ⟨left, right⟩
  obtain ⟨one, two⟩ := reset_digits over
  rw [pair.parse, one, two]
  decide +kernel

/-- The bytes behind an equation of lists. -/
theorem byteField {a : Word} {bytes : List UInt8}
    (h : ShaReply.argument m a (word bytes.length) = bytes) :
    FieldAt m a bytes := by
  intro j lt
  have fit : j < (ShaReply.argument m a (word bytes.length)).length := by rwa [h]
  have := List.getElem_of_eq h fit
  rw [← this]
  simp [ShaReply.argument]

/-- The path after both integers are in their slots. -/
private theorem laxPair (cover : lib.Covers (secpLibrary p encode sig))
    (h : LaxMemory p S fs start sp obj guard back g u.mem) (frame : StackFrame S 53248 128 sp)
    (objStack : Part (obj, 64) S) (objAway : Apart (laxRange sp) (obj, 64))
    (user : back.toNat < 2 ^ 47) (tls : u.fsBase = fs) (top : u.regs 4 = sp)
    (df : u.directionFlag = false) (pair : u.regs 13 = sp) (result : u.regs 12 = obj)
    (kept : u.regs 14 = g 14 ∧ u.regs 15 = g 15) {a b : List UInt8} {x y : Nat}
    (fields : LaxFields body a b x y) (site : Eval.PubKey.LaxSite laxRule a.length b u.pc)
    (marker : u.regs 1 = Eval.PubKey.strictMarker a.length)
    (slots : FieldAt u.mem sp (compactField (Eval.PubKey.writtenDigits a) ++
      compactField (Eval.PubKey.writtenDigits b)))
    (next : ∀ v, CallSite (sp + 128#64) fs g back v →
      Changes [laxRange sp, (obj, 64)] start v.mem → LaxAnswer sig body obj v →
      Served p lib post v) : Served p lib post u := by
  by_cases both : a.length ≤ 32 ∧ b.length ≤ 32
  · obtain ⟨left, right⟩ := both
    have input : ShaReply.argument u.mem sp 64 = compactField a ++ compactField b := by
      rw [Eval.PubKey.writtenDigits, Eval.PubKey.writtenDigits, ite_eq_left left,
        ite_eq_left right] at slots
      refine ShaReply.reads ?_ ?_ slots <;>
        rw [List.length_append, compactField_length left, compactField_length right] <;> decide
    rw [Eval.PubKey.strictMarker, ite_eq_left left] at marker
    have path : u.pc = laxRule + 848 ∨ u.pc = laxRule + 761 := by
      rcases site with at_ | ⟨-, at_⟩
      · rw [Eval.PubKey.strictEnd, ite_eq_left right] at at_
        exact .inl at_
      · rw [ite_eq_left left] at at_
        exact .inr at_
    obtain ⟨pc0, r0, f0, m0, fs0⟩ := u
    dsimp only at *
    subst tls
    obtain ⟨-, u1, path1, call1, b7, b6, b2⟩ := laxMeasured (f := f0) h.session.linked
      (h.session.room frame (by decide)) top pair result marker path h.session.secp.slotRead
      h.session.secp.slot
    refine .code path1 (compactCall cover h frame objStack objAway call1
      (path1.direction.trans df) (by decide) b7 b6 b2 fun u2 code site2 h2 _ status reply => ?_)
    rw [input] at reply
    obtain ⟨-, rfl, object⟩ := reply
    obtain ⟨pc2, r2, f2, m2, fs2⟩ := u2
    obtain ⟨pc3, top3, kept3, tls3, df3⟩ := site2
    dsimp only at *
    subst tls3
    have keep3 : r2 14 = g 14 ∧ r2 15 = g 15 :=
      ⟨(kept3 14 (by decide)).trans kept.1, (kept3 15 (by decide)).trans kept.2⟩
    have first : (compactField a ++ compactField b).take 32 = compactField a := by
      rw [List.take_append_of_le_length (compactField_length left).ge,
        List.take_of_length_le (compactField_length left).le]
    have second : (compactField a ++ compactField b).drop 32 = compactField b := by
      rw [List.drop_append_of_le_length (compactField_length left).ge,
        List.drop_of_length_le (compactField_length left).le, List.nil_append]
    unfold compactOutput compactCode at object
    unfold compactCode at status
    rw [first, second, compactField_value, compactField_value] at object status
    have parsed := fields.parse
    by_cases small : natOfBytes a < groupOrder ∧ natOfBytes b < groupOrder
    · rw [ite_eq_left small] at object status
      rw [keptDigits, keptDigits, ite_eq_left small, ite_eq_left small.symm, compactField_value,
        compactField_value] at parsed
      obtain ⟨-, u3, path3, pc4, tls4, mem4, top4, kept4, one⟩ :=
        laxFinish (p := p) (f := f2) (fs := fs2) h2.session.linked (.inr ⟨pc3, status⟩)
      refine .code path3 (laxDone (mem4 ▸ h2) frame user pc4 tls4 (top4.trans top3)
        (path3.direction.trans df3) ⟨(kept4 14 (by decide)).trans keep3.1,
          (kept4 15 (by decide)).trans keep3.2⟩ ?_ next)
      unfold LaxAnswer
      rw [parsed]
      exact ⟨by rw [one]; rfl, by rw [mem4]; exact object⟩
    · rw [ite_eq_right small] at status
      obtain ⟨one, two⟩ := reset_digits small
      rw [one, two] at parsed
      exact laxZero (u := ⟨pc2, r2, f2, m2, fs2⟩) cover h2 frame objStack objAway user rfl top3 df3
        ((kept3 13 (by decide)).trans pair) ((kept3 12 (by decide)).trans result) keep3
        (.inr (.inr ⟨pc3, status⟩)) (parsed.trans (by decide +kernel)) next
  · refine laxZero cover h frame objStack objAway user tls top df pair result kept ?_
      (wide_zero fields both) next
    rcases site with at_ | ⟨rfl, at_⟩
    · rw [Eval.PubKey.strictEnd] at at_
      by_cases right : b.length ≤ 32
      · rw [ite_eq_left right] at at_
        rw [Eval.PubKey.strictMarker, ite_eq_right fun left => both ⟨left, right⟩] at marker
        exact .inr (.inl ⟨at_, marker⟩)
      · rw [ite_eq_right right] at at_
        exact .inl at_
    · rw [ite_eq_right fun left => both ⟨left, by decide⟩] at at_
      exact .inl at_

/-- The lax DER parser agrees with the reference parser. -/
theorem parseLax (cover : lib.Covers (secpLibrary p encode sig)) (ses : KeySession p S fs u.mem)
    (frame : StackFrame S 53248 128 sp)
    (call : Calling (sp + 128#64) fs g m laxRule back u) (df : u.directionFlag = false)
    (user : back.toNat < 2 ^ 47) (dst : u.regs 7 = obj) (src : u.regs 6 = data)
    (len : u.regs 2 = word body.length) (bound : body.length ≤ 520)
    (objStack : Part (obj, 64) S) (objAway : Apart (laxRange sp) (obj, 64))
    (read : UserSpan p.readable data body.length) (away : Apart S (data, body.length))
    (bytes : FieldAt u.mem data body)
    (next : ∀ v, CallSite (sp + 128#64) fs g back v →
      Changes [laxRange sp, (obj, 64)] u.mem v.mem → LaxAnswer sig body obj v →
      Served p lib post v) : Served p lib post u := by
  have room := ses.room frame (by decide)
  have link := call.link
  have top := call.top
  have at_ : sp + 128#64 - 8 = sp + 120#64 := by
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    exact congrArg (sp + ·) (by decide)
  rw [top, at_] at link
  rw [at_] at top
  have pc := call.pc
  have tls := call.tls
  have kept := call.kept
  obtain ⟨pc0, r0, f0, m0, fs0⟩ := u
  dsimp only at *
  rw [show (laxRule : Word) = laxRule + 0 from (BitVec.add_zero _).symm] at pc
  subst pc tls
  obtain ⟨-, u1, path1, low, call1, b7, b6, b2, keep1, saved1⟩ := laxEnter (f := f0) ses.linked
    room top kept ses.tls (ses.guardAway.mono frame.inside).reads rfl link ses.secp.slotRead
    (ses.slotAway.mono frame.inside).reads ses.secp.slot
  obtain ⟨ses1, canary1⟩ := ses.changes keep1 fun r mem => by
    obtain rfl : r = (sp + 0, 120) := by simpa [spots] using mem
    exact frame.slot 0 120 (by decide)
  have h1 : LaxMemory p S fs0 m0 sp obj (readLE m0 (fs0 + 40#64) 8) back g (cleared low sp) :=
    ⟨ses1, canary1, saved1, keep1.parts fun r mem => by
      obtain rfl : r = (sp + 0, 120) := by simpa [spots] using mem
      exact ⟨_, List.mem_cons_self, (frameRange_slot 0 120 (by decide))⟩⟩
  refine .code path1 (compactCall cover h1 frame objStack objAway call1
    (path1.direction.trans df) (by decide) b7 (b6.trans dst) b2 fun u2 _ site2 h2 pair2 _ _ => ?_)
  rw [cleared_zero] at pair2
  obtain ⟨pc2, r2, f2, m2, fs2⟩ := u2
  obtain ⟨pc3, top3, kept3, tls3, df3⟩ := site2
  dsimp only at *
  subst pc3 tls3
  have three : r2 3 = word body.length := (kept3 3 (by decide)).trans len
  have five : r2 5 = data := (kept3 5 (by decide)).trans src
  have twelve : r2 12 = obj := (kept3 12 (by decide)).trans dst
  have pair3 : r2 13 = sp := kept3 13 (by decide)
  have keep3 : r2 14 = g 14 ∧ r2 15 = g 15 := ⟨kept3 14 (by decide), kept3 15 (by decide)⟩
  have code3 := h2.session.linked .laxDer
  have bytes2 : FieldAt m2 data body := fun j hj =>
    (h2.trail.byte (Clear.apart (r := (data, body.length)) fun r mem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl
      · exact away.mono frame.inside
      · exact away.mono objStack) hj).trans (bytes j hj)
  cases parsed : Der.parseLax body with
  | none =>
    obtain ⟨-, u3, path3, mem3, tls4, pc4, zero4, r4, -, -, -, r14, r15⟩ :=
      rejectHeaders (f := f2) (fs := fs2) code3.1 code3.2 five three read bytes2 bound parsed
    refine .code path3 (laxDone (mem3 ▸ h2) frame user pc4 tls4 (r4.trans top3)
      (path3.direction.trans df3) ⟨r14.trans keep3.1, r15.trans keep3.2⟩ ?_ next)
    unfold LaxAnswer
    rw [parsed, zero4]
    rfl
  | some value =>
    obtain ⟨a, b, x, y, pair⟩ := laxFields_of_parse (r := value.1) (s := value.2) parsed
    have aligned (n : Nat) (h : 0 < n ∧ n ≤ 32) := slotAligned (sp := sp) frame.aligned h.1 h.2
    have pairPart : Part (sp, 64) S := by
      have := ((lowSlot (sp := sp) 0#64 64 (by decide)).trans
        (.head (n := 53376) (by decide))).trans frame.inside
      rwa [BitVec.add_zero] at this
    obtain ⟨-, u3, path3, site4, tls4, keep4, slots, marker, r4, r12, r13, r14, r15⟩ :=
      laxFill (f := f2) (fs := fs2) bytes2 bound pair code3.1 code3.2 three five read pair3
        (span_part ses.write pairPart (by norm_num)) (fun h => (aligned _ h).1)
        (fun h => (aligned _ h).2) (byteField pair2) (away.mono pairPart).reads
    have h3 := h2.step (heap := u3.mem) frame objStack objAway
      (Changes.framed (rs := [(sp, 64)]) keep4 List.mem_cons_self) fun r mem => by
        obtain rfl : r = (sp, 64) := by simpa using mem
        have := lowSlot (sp := sp) 0#64 64 (by decide)
        exact .inl (by rwa [BitVec.add_zero] at this)
    exact .code path3 (laxPair cover h3 frame objStack objAway user tls4 (r4.trans top3)
      (path3.direction.trans df3) r13 (r12.trans twelve) ⟨r14.trans keep3.1, r15.trans keep3.2⟩
      pair site4 marker slots next)

end BtcLean.Impl.ISA.X86.CheckSig
