import BtcLean.Impl.ISA.X86.InterpreterAppendCode
import BtcLean.Impl.ISA.X86.InterpreterExits
import BtcLean.Impl.ISA.X86.InterpreterIfDupFree
import BtcLean.Impl.ISA.X86.InterpreterIfDupSaveCode
import BtcLean.Impl.ISA.X86.InterpreterIfDupTest
import BtcLean.Impl.ISA.X86.InterpreterPushCopy
import BtcLean.Impl.ISA.X86.InterpreterSaveSite
import BtcLean.Impl.ISA.X86.InterpreterShuffle

/-!
  # OP_IFDUP on x86-64

  Checked claims:
  * `Loaded.pushCopy`: the push function puts a copy of a vector on the
    stack, with room for it and without.
  * `ifDupRuns`: OP_IFDUP has the result of the reference with at most three
    requests for storage. With an empty stack it fails with the status 17.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open BtcLean.Script (castToBool)
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m0 : Memory} {fs old out c back slot : Word} {E : EvalCall}
  {mine : List (Word × Nat)} {k n room cap : Nat}
  {last bytes : List UInt8} {rows front : List StackRow} {row : StackRow} {vs : List Spare}
  {g : Nat → Word} {u : State} {post : State → Prop}

/-- A call puts a copy of one of the vectors on top of the stack. -/
theorem Loaded.pushCopy (helpers : StackHelpers p base)
    (fixed : EvalFixed p H lib S base start fs E)
    (h : Loaded H S base start E mine (k + 1 + growth rows.length cap) u.mem n old room last out cap
      rows vs [])
    (mem : ⟨slot, c, bytes⟩ ∈ vs) (short : bytes.length ≤ 520)
    (call : Calling E.sp fs g m0 coreAMD64StackPushBase back u) (df : u.directionFlag = false)
    (user : back.toNat < 2 ^ 47) (dst : u.regs 7 = E.vec) (src : u.regs 6 = E.sp + slot)
    (few : rows.length ≤ 4000256)
    (next : ∀ v out' cap' a, CallSite E.sp fs g back v →
      Loaded H S base start E mine k v.mem n old room last out' cap'
        (rows ++ [⟨a, bytes.length, bytes⟩]) vs [] → Served p lib post v) :
    Served p lib post u := by
  have fits := h.stage.stack.fits
  by_cases full : rows.length = cap
  · rw [growth_full full.ge] at h
    exact h.append helpers fixed mem short call df user dst src full few next
  · exact h.fewer.pushRoom helpers fixed mem short call df user dst src
      (by omega) fun v a site rest => next v out cap a site rest

/-- The code copies the top element to the frame. Then it goes to the test, or
to the release if the element is empty. -/
theorem ifDupSave (fixed : EvalFixed p H lib S base start fs E)
    (h : Loaded H S base start E mine (k + 1) u.mem n old room last out cap (front ++ [row]) [] [])
    (site : EvalSite fs E (evalEntry + BitVec.ofNat 64 4755) u)
    (next : ∀ v t, Loaded H S base start E mine k v.mem n old room last out cap (front ++ [row])
      [⟨672#64, t, row.bytes⟩] [] →
      EvalSite fs E (evalEntry + BitVec.ofNat 64 (if row.bytes.length = 0 then 5027 else 4923)) v →
      v.regs 7 = t → v.regs 3 = word row.bytes.length → v.regs 14 = word row.bytes.length →
      Served p lib post v) : Served p lib post u := by
  have mem : ((672#64 : Word), 24) ∈ spareSlots := by decide
  have short : row.bytes.length ≤ 520 := h.stage.short row (by simp)
  have lt : front.length < (front ++ [row]).length := by simp
  have len : (front ++ [row]).length = front.length + 1 := by simp
  have header := h.stage.headers lt
  rw [List.getElem_append_right le_rfl] at header
  simp only [Nat.sub_self, List.getElem_cons_zero] at header
  have body := h.stage.body fixed
  rw [len] at body
  have source : Source E out (front ++ [row]) [] (out + word (24 * front.length)) row.ptr
      row.bytes := .inl ⟨front.length, lt, rfl, by simp, by simp⟩
  obtain ⟨pc, r, f, m, fsU⟩ := u
  obtain ⟨pcE, top, frameU, scriptU, tls, df⟩ := site
  dsimp only at *
  subst pcE tls
  obtain ⟨-, v, path, g, heap, g5, g12, keep, ok, req⟩ := ifDupFirst (f := f) (fs := fsU) body top
    frameU rfl header.1 header.2.1 short
  refine .code path ?_
  have dfV := path.direction.trans df
  have cleared := h.changes fixed keep rfl (by simp) (by decide) (by decide)
  have now : Loaded H S base start E mine (k + 1) v.mem n old room last out cap
      (front ++ [row]) [] [] := by
    by_cases none : row.bytes.length = 0
    · rw [Requested, ite_eq_left none] at req
      rw [req.1.mem]
      exact cleared
    · rw [Requested, ite_eq_right none] at req
      exact cleared.calls fixed ((link_changes req.1).parts
        (List.forall_mem_singleton.mpr ⟨_, List.mem_cons_self, .offsets (by decide)⟩))
  refine now.copy (D := E.sp + 672#64) fixed source (.inl ⟨672#64, mem, by simp, rfl⟩) short rfl
    (ifDupGot p) (by rw [len]; exact ifDupHold rfl short (g5.trans frameU) ok _)
    (fun some => ifDupBack some) (by decide) req dfV rfl
    fun x t drafted site extra dfX _ => ?_
  have x5 := (site.kept 5 (by decide)).trans (show ifDupRegs g _ t 5 = _ from g5.trans frameU)
  have x12 := (site.kept 12 (by decide)).trans (show ifDupRegs g _ t 12 = _ from g12.trans scriptU)
  have x3 : x.regs 3 = word row.bytes.length := site.kept 3 (by decide)
  have x14 : x.regs 14 = word row.bytes.length := site.kept 14 (by decide)
  have linked := fixed.linked.work fixed.ses drafted.loaded.stage.work
  obtain ⟨pcX, rX, fX, mX, fsX⟩ := x
  obtain ⟨pcE, tlsX, topX, keptX, -⟩ := site
  dsimp only at *
  subst pcE tlsX
  obtain ⟨-, z, pathZ, siteZ, z7⟩ := ifDupFinish (f := fX) (fs := fsX) linked
    (fixed.frame.room fixed.ses (by decide)) topX x5 x3 short extra
  refine .code pathZ (next z t ?_ ⟨siteZ.pc, siteZ.top, (siteZ.kept 5 (by decide)).trans x5,
    (siteZ.kept 12 (by decide)).trans x12, siteZ.tls, pathZ.direction.trans dfX⟩ z7
    ((siteZ.kept 3 (by decide)).trans x3) ((siteZ.kept 14 (by decide)).trans x14))
  rw [siteZ.mem]
  refine drafted.slot (os := [(680#64, 8)]) fixed mem ?_ rfl (by simp) (by simp) (by decide)
    (by decide) (by decide) ?_
  · exact StackReads.spot .refl _ (by decide)
  · rw [BitVec.add_assoc]
    exact StackReads.eight _ _ _

/-- OP_IFDUP. -/
theorem ifDupRuns : StackGrows 3 0x73 := by
  refine StackGrows.shuffleWith .ifDup 1 ifDupFew ifDupExit (by decide) rfl (fun _ _ _ _ => rfl)
    (fun stack few => ?_) ?_
  · match stack, few with
    | [], _ => rfl
  intro p H lib S base start fs E mine k n old room last out cap front mid u post helpers fixed h
    site size few done
  match mid, size with
  | [row], _ => ?_
  replace h := h.less (k := k + (2 + share (front ++ [row]).length) + 1)
    (by unfold wide; omega)
  have short := h.short row (by simp)
  have result := done (if castToBool row.bytes then row.bytes :: stackItems (front ++ [row])
    else stackItems (front ++ [row])) (by
      simp only [stackItems, List.reverse_append, List.map_append]
      simp [Script.Interpreter.shuffle])
  refine ifDupSave fixed h.loaded site fun v t h site r7 r3 r14 => ?_
  have vec := h.vecs _ List.mem_cons_self
  have can : row.bytes.length ≠ 0 → UserSpan p.readable t row.bytes.length := fun some =>
    ((h.source fixed (src := E.sp + 672#64) (a := t) (bytes := row.bytes)
      (.inr ⟨_, List.mem_cons_self, rfl, rfl, rfl⟩) short).2.2.2 some).1
  have cell := (h.stage.body fixed).vecAt
  have linked := fixed.linked.work fixed.ses h.stage.work
  obtain ⟨pcV, rV, fV, mV, fsV⟩ := v
  obtain ⟨pcE, top, frame, script, tls, df⟩ := site
  dsimp only at *
  subst pcE tls
  obtain ⟨-, w, path, test⟩ := ifDupTest (f := fV) (fs := fsV) linked
    (fixed.frame.room fixed.ses (by decide)) top frame r7 r3 cell short can vec.data
  refine .code path ?_
  have dfW := path.direction.trans df
  unfold IfDupChosen at test
  by_cases yes : castToBool row.bytes
  · simp only [yes, ↓reduceIte] at test result
    obtain ⟨g, g5, g12, call, dst, src⟩ := test
    have link : Changes (spots E.sp callSlots) mV w.mem := (link_changes call).parts
      (List.forall_mem_singleton.mpr ⟨_, List.mem_cons_self, .offsets (by decide)⟩)
    refine ((h.calls fixed link).ready (by simp)).pushCopy helpers fixed List.mem_cons_self short
      call dfW (by decide) dst src (by simp; omega) fun z out' cap' a siteZ h2 => ?_
    have vec2 := h2.vecs _ List.mem_cons_self
    have linked2 := fixed.linked.work fixed.ses h2.stage.work
    obtain ⟨pcZ, rZ, fZ, mZ, fsZ⟩ := z
    obtain ⟨pcE, topZ, keptZ, tlsZ, dfZ⟩ := siteZ
    dsimp only at *
    subst pcE tlsZ
    have z5 := (keptZ 5 (by decide)).trans (g5.trans frame)
    have z12 := (keptZ 12 (by decide)).trans (g12.trans script)
    obtain ⟨-, x, pathX, siteX, x5, x12, held⟩ := ifDupReload (f := fZ) (fs := fsZ) linked2
      (fixed.frame.room fixed.ses (by decide)) topZ z5 vec2.first vec2.stop
    refine .code pathX (ifDupFree fixed (siteX.mem.symm ▸ h2) short ⟨siteX.pc, siteX.top,
      x5.trans z5, x12.trans z12, siteX.tls, pathX.direction.trans dfZ⟩ held fun v h site => ?_)
    exact result.going fixed v _ _ _ _ _ _ site (by simp [stackItems]) h.stage
  · simp only [yes, Bool.false_eq_true, ↓reduceIte] at test result
    obtain ⟨g, g5, g12, g14, siteW, w7⟩ := test
    refine ifDupFree fixed (siteW.mem.symm ▸ h) short ⟨siteW.pc, siteW.top,
      (siteW.kept 5 (by decide)).trans (g5.trans frame),
      (siteW.kept 12 (by decide)).trans (g12.trans script), siteW.tls, dfW⟩
      ⟨w7, (siteW.kept 14 (by decide)).trans (g14.trans r14)⟩ fun v h site => ?_
    exact result.going fixed v _ _ _ _ _ _ site rfl h.stage.fewer

end BtcLean.Impl.ISA.X86.Interpreter
