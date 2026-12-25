import BtcLean.Impl.ISA.X86.NestedPush
import BtcLean.Impl.ISA.X86.NestedRules

/-!
  # The unlocking script is compared with the push on x86-64

  Checked claims:
  * The return address of the last call shows whether the unlocking script
    is one push of the redeem script.
  * The copy of the redeem script is released.
-/

namespace BtcLean.Impl.ISA.X86.ScriptHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig hiding Linked
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m heap : Memory} {fs out stop out' dst new keep cp d size ptr back : Word}
  {R : VerifyCall} {mine temp : List (Word × Nat)} {k l pl version cap cap' c : Nat}
  {rows rows' : List StackRow} {code program : List UInt8} {u : State} {post : State → Prop}
  {g : Nat → Word} {vals : List (Word × Nat × Word)}

/-- The variables after the comparison. -/
abbrev matchedCells (keep size ptr : Word) : List (Word × Nat × Word) :=
  [(300#64, 4, size), (272#64, 8, ptr), (56#64, 8, keep)]

/-- The vector with the copy of the redeem script is released. -/
private theorem dropVector (fixed : VerifyFixed p H lib S base start fs R)
    (linked : Witness.Linked p base) (above : Above vals)
    (gap : ∀ z ∈ cellSlots vals, SlotsApart (18446744073709551592#64, 8) z)
    (h : VerifyStage H S base start R mine k u.mem vals out cap rows out' cap' rows'
      ((cp, l) :: temp))
    (call : Calling R.sp fs g m Witness.releaseEntry back u) (df : u.directionFlag = false)
    (user : back.toNat < 2 ^ 47) (obj : u.regs 7 = R.sp + 208#64) (small : l < 2 ^ 64)
    (first : (208#64, 8, cp) ∈ vals) (last : (224#64, 8, cp + word l) ∈ vals) (some : cp ≠ 0)
    (next : ∀ v heap, CallSite R.sp fs g back v →
      Changes (spots R.sp [(18446744073709551592#64, 8)]) u.mem heap →
      H.Keeps ([(cp, l)] ++ spots R.sp scratchSlots) heap v.mem →
      VerifyStage H S base start R mine k heap vals out cap rows out' cap' rows'
        ((cp, l) :: temp) →
      VerifyStage H S base start R mine k v.mem vals out cap rows out' cap' rows' temp →
      Served p lib post v) : Served p lib post u := by
  have full : R.sp + 18446744073709551584#64 + 32#64 = R.sp := by
    rw [BitVec.add_assoc]
    exact BitVec.add_zero _
  have frame := fixed.frame.callee (inner := R.sp + 18446744073709551584#64) (taken := 32)
    (low := 4104) full.symm (by decide) (by decide) (by decide)
  have low : R.sp + 18446744073709551584#64 - BitVec.ofNat 64 4104 =
      R.sp + 18446744073709547480#64 := by
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  obtain ⟨-, t, path, call2, t7, t6, same⟩ := Witness.releaseVector (vec := R.sp + 208#64)
    (ptr := cp) (n := l) (guard := R.guard) (sp := R.sp + 18446744073709551584#64) (g := g) (m := m)
    (linked.work fixed.ses h.work) (frame.room fixed.ses (by decide)) (by rw [full]; exact call)
    obj fixed.ses.tls (frame.guard fixed.ses) ((fixed.ses.canary h.work).trans fixed.guard)
    (span_part fixed.ses.read (fixed.slot 208#64 24 (by decide)) (by norm_num)) (by
      rw [low]
      exact (show SlotsApart (18446744073709547480#64, 4136) (208#64, 24) by decide).spots.reads)
    (h.cells _ first) (by
      rw [BitVec.add_assoc]
      exact h.cells _ last) some
  rw [full] at call2
  rw [BitVec.add_assoc] at same
  have h2 := (h.put fixed 18446744073709551592#64 8 (fun m a => StackReads.eight ..)
    (w := R.guard) (by decide) (by decide) gap).forget (news := vals)
      fun v mem => List.mem_cons_of_mem _ mem
  have h3 : VerifyStage H S base start R mine k t.mem vals out cap rows out' cap' rows'
    ((cp, l) :: temp) := same.symm ▸ h2
  have keep : Changes (spots R.sp [(18446744073709551592#64, 8)]) u.mem t.mem := by
    rw [same]
    exact storeLE_changes
  exact .code path (h3.destroy fixed above call2 (path.direction.trans df) user t7 t6 small
    fun v site keep' h4 => next v t.mem site keep keep' h3 h4)

/-- The bytes are compared, and the copy goes back. -/
private theorem nestedCompared (fixed : VerifyFixed p H lib S base start fs R)
    (linked : Witness.Linked p base) (short : code.length ≤ 520) (small : program.length ≤ 520)
    (site : NestedSite fs R out stop out' (verifyEntry + 3225) u)
    (result : u.regs 0 = R.sp + 272#64)
    (script : HeapScript u.mem (R.sp + 272#64) d c (Script.pushEncoding code)) (some : cp ≠ 0)
    (bytes : ShaReply.argument u.mem new (word program.length) = program)
    (h : VerifyStage H S base start R mine k u.mem (builtCells R keep cp size ptr code.length ++
        nestCells R dst code.length version new program.length out' cap') out cap rows out' cap'
        rows' (scriptBlocks d c ++ (cp, code.length) :: (new, program.length) ::
          heldBlocks dst code.length))
    (next : ∀ v, NestedSite fs R out stop out' (if R.sigCode = Script.pushEncoding code then
        verifyEntry + 3339 else verifyEntry + 3655) v →
      ShaReply.argument v.mem new (word program.length) = program →
      VerifyStage H S base start R mine k v.mem (matchedCells keep size ptr ++
        nestCells R dst code.length version new program.length out' cap') out cap rows out' cap'
        rows' (scriptBlocks d c ++ (new, program.length) :: heldBlocks dst code.length) →
      Served p lib post v) : Served p lib post u := by
  have room := fixed.frame.room fixed.ses (by decide)
  have few := push_short code
  obtain ⟨names, trail, -⟩ := h.trail
  have sig := fixed.sig.now trail
  have objRead : UserSpan p.readable (R.sp + 272#64) 32 :=
    span_part fixed.ses.read (fixed.slot 272#64 32 (by decide)) (by norm_num)
  have dataRead : UserSpan p.readable d (Script.pushEncoding code).length := by
    rcases script.form with ⟨inline, rfl, -, -⟩ | ⟨large, block⟩
    · exact fixed.ses.readable h.work (r := (R.sp + 272#64, (Script.pushEncoding code).length))
        ⟨S, List.mem_cons_self, (Part.head (by omega)).trans (fixed.slot 272#64 28 (by decide))⟩
        (by dsimp only; omega)
    · refine fixed.ses.readable h.work (r := (d, (Script.pushEncoding code).length))
        ⟨(d, c), List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _
          (List.mem_append_right _ (List.mem_append_left _ ?_)))), .head block.fits⟩
        (by dsimp only; omega)
      rw [scriptBlocks_some large]
      exact List.mem_singleton_self _
  obtain ⟨pc, r, f, m, fsU⟩ := u
  have at_ : pc = verifyEntry + 3225 := site.pc
  have at' : fsU = fs := site.tls
  dsimp only at h script result bytes sig
  subst at_ at'
  obtain ⟨-, t, path, call, t7⟩ := comparePush (f := f) (fs := fsU) (vec := R.sp + 208#64)
    (keep := keep) (sig := R.sig) (fixed.linked.work fixed.ses h.work) room site.top site.frame
    result (fun v mem => h.cells v (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl <;> simp [nestCells, VerifyCall.cells])) script.storage
    sig.object objRead sig.objectRead dataRead sig.read (by omega)
    (sig.small.trans (by decide)) script.bytes sig.bytes
  have h1 := (h.link fixed builtAbove call).permTemp List.perm_middle
  refine .code path (dropVector fixed linked builtAbove (fun z mem => ?_) h1 call
    (path.direction.trans site.direction) (by split <;> decide) t7 (by omega) (by simp) (by simp)
    some fun v heap back keep1 keep2 h2 h3 => ?_)
  · exact (show ∀ z ∈ [((300#64 : Word), 4), (272#64, 8), (32#64, 8), (56#64, 8), (208#64, 8),
      (224#64, 8)] ++ nestSlots, SlotsApart (18446744073709551592#64, 8) z by decide) z
        (nestMore (extra := builtCells R keep cp size ptr code.length) rfl z mem)
  · refine next v (site.returned back) ?_ (h3.forget fun v mem => ?_)
    · have own : (new, program.length) ∈ scriptBlocks d c ++ (new, program.length) ::
        heldBlocks dst code.length := List.mem_append_right _ List.mem_cons_self
      refine (h2.bytes (rs := [(cp, code.length)]) (os := scratchSlots) fixed
        (.inr (List.mem_cons_of_mem _ own)) (by omega) keep2 (List.forall_mem_singleton.mpr
          (h2.firstApart own)) (by decide) (by decide)).trans ?_
      refine (h1.bytesStored fixed (.inr (List.mem_cons_of_mem _ own)) (by omega) keep1 (by decide)
        (by decide)).trans ?_
      exact (h.bytesStored fixed (.inr (by simp)) (by omega) (linkChanges call) (by decide)
        (by decide)).trans bytes
    · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at mem ⊢
      tauto

/-- The push is built and compared with the unlocking script. -/
theorem nestedMatch (fixed : VerifyFixed p H lib S base start fs R)
    (linked : Witness.Linked p base)
    (h : Pushing p H S base start fs R mine (k + 1) code program dst new version keep out stop cap
      rows out' cap' rows' cp heap u) (short : code.length ≤ 520) (small : program.length ≤ 520)
    (next : ∀ v d c size ptr, NestedSite fs R out stop out'
        (if R.sigCode = Script.pushEncoding code then verifyEntry + 3339 else
          verifyEntry + 3655) v →
      FieldSize size (Script.pushEncoding code).length c → (c ≠ 0 → ptr = d) →
      ShaReply.argument v.mem new (word program.length) = program →
      VerifyStage H S base start R mine k v.mem (matchedCells keep size ptr ++
        nestCells R dst code.length version new program.length out' cap') out cap rows out' cap'
        rows' (scriptBlocks d c ++ (new, program.length) :: heldBlocks dst code.length) →
      Served p lib post v) : Served p lib post u := by
  refine nestedPushed fixed h short small fun v d c site result script bytes h1 => ?_
  refine nestedCompared fixed linked short small site result script h.some bytes h1
    fun w siteW bytesW h2 => next w d c _ _ siteW ?_ ?_ bytesW h2
  · have at28 : R.sp + 272#64 + 28#64 = R.sp + 300#64 := by
      rw [BitVec.add_assoc]
      rfl
    rcases script.form with ⟨inline, -, none, size⟩ | ⟨large, block⟩
    · rw [at28] at size
      exact .inl ⟨size, inline, none⟩
    · have size := block.size
      rw [at28] at size
      exact .inr ⟨size, by omega⟩
  · intro some
    rcases script.form with ⟨-, -, none, -⟩ | ⟨-, block⟩
    · exact absurd none some
    · exact block.ptr

end BtcLean.Impl.ISA.X86.ScriptHash
