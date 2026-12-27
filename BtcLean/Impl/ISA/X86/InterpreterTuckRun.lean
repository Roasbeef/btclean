import BtcLean.Impl.ISA.X86.InterpreterMiddleCode
import BtcLean.Impl.ISA.X86.InterpreterTuckRoom

/-!
  # OP_TUCK on x86-64

  Checked claims:
  * `tuckInsert`: the code after the copy inserts it below the two top
    elements, in the same outer block or in a larger one.
  * `tuckRuns`: OP_TUCK has the result of the reference with at most three
    requests for storage. If an element is missing it fails with the
    status 17.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig

set_option maxRecDepth 65536

/-- The copy of the top element. -/
theorem tuckSave : SaveSite 832#64 1 2 5940 (fun n => if n = 0 then 9496 else 6119)
    (fun _ _ _ => True) TuckCopied (fun _ => True) :=
  SaveSite.of tuckFirst tuckFirstGot tuckFirstHold tuckFirstBack tuckFirstFinish
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (by decide) (by decide)

/-- The release of the vector. -/
theorem tuckFree : FreeSite 832#64 (fun _ => 6161) 638 (fun _ _ _ => True) :=
  FreeSite.of tuckFirstFree tuckFirstFreed (by decide)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start : Memory} {fs old out t : Word} {E : EvalCall}
  {mine : List (Word × Nat)} {k n room cap : Nat} {last bytes : List UInt8}
  {front : List StackRow} {x y : StackRow} {vs : List Spare}
  {u : State} {post : State → Prop}

/-- The insertion with room and without. -/
theorem tuckInsert (fixed : EvalFixed p H lib S base start fs E)
    (h : Loaded H S base start E mine (k + 1 + growth (front ++ [x, y]).length cap) u.mem n old room
      last out cap (front ++ [x, y]) vs [])
    (mem : ⟨832#64, t, bytes⟩ ∈ vs) (short : bytes.length ≤ 520) (few : front.length + 2 ≤ 4000000)
    (site : EvalSite fs E
      (evalEntry + BitVec.ofNat 64 (if bytes.length = 0 then 9496 else 6119)) u)
    (at_ : TuckCopied E.vec (nextPlace out (front ++ [x, y])) (out + word (24 * cap))
      bytes.length u.regs)
    (next : TuckDone p H lib post S base start fs E mine k n old room last front x y vs bytes) :
    Served p lib post u := by
  have len : (front ++ [x, y]).length = front.length + 2 := by simp
  have body := h.stage.body fixed
  rw [len] at body
  rw [nextPlace, len] at at_
  obtain ⟨pcU, r, f, m, fsU⟩ := u
  obtain ⟨pcE, top, frame, script, tls, df⟩ := site
  dsimp only at *
  subst pcE tls
  obtain ⟨-, v, path, g, g5, g12, rest⟩ := tuckTest (f := f) (fs := fsU) body top frame short at_
  refine .code path ?_
  have dfV := path.direction.trans df
  unfold TuckTested at rest
  by_cases full : front.length + 2 = cap
  · rw [ite_eq_left full] at rest
    rw [growth_full (len.trans full).ge] at h
    obtain ⟨call, dst, pos, src⟩ := rest
    have link : Changes (StackBlock.spots E.sp callSlots) m v.mem := (link_changes call).parts
      (List.forall_mem_singleton.mpr ⟨_, List.mem_cons_self, .offsets (by decide)⟩)
    refine (h.calls fixed link).middle (i := front.length) fixed mem short call dfV (by decide) dst
      pos src (len.trans full) (by omega) (by simp) fun z out' cap' a siteZ last => ?_
    rw [insertRow_append] at last
    exact next z out' cap' a last ⟨siteZ.pc, siteZ.top, (siteZ.kept 5 (by decide)).trans
      (g5.trans frame), (siteZ.kept 12 (by decide)).trans (g12.trans script), siteZ.tls,
      siteZ.direction⟩
  · rw [ite_eq_right full] at rest
    obtain ⟨regs, req⟩ := rest
    have fits := h.stage.stack.fits
    have link : Changes (StackBlock.spots E.sp callSlots) m v.mem := by
      by_cases none : bytes.length = 0
      · rw [Requested, ite_eq_left none] at req
        exact req.1.mem ▸ .refl
      · rw [Requested, ite_eq_right none] at req
        exact (link_changes req.1).parts
          (List.forall_mem_singleton.mpr ⟨_, List.mem_cons_self, .offsets (by decide)⟩)
    exact tuckRoom fixed (h.calls fixed link).fewer mem short (by omega)
      (g5.trans frame) (g12.trans script) regs req dfV next

/-- OP_TUCK. -/
theorem tuckRuns : StackGrows 3 0x7d := by
  refine StackGrows.shuffle .tuck 2 tuckFew tuckExit (by decide) rfl (fun _ _ _ _ => rfl)
    (fun stack few => ?_) ?_
  · match stack, few with
    | [], _ => rfl
    | [_], _ => rfl
  intro p H lib S base start fs E mine k n old room last out cap front mid u post fixed h site size
    few done
  match mid, size with
  | [a, b], _ => ?_
  have result := done (stackItems (front ++ [b, a, b]))
    (by simp [stackItems, Script.Interpreter.shuffle])
  replace h := h.less (k := k + (2 + share (front ++ [a, b]).length) + 1)
    (by unfold wide; omega)
  have shortB := h.short b (by simp)
  have split : front ++ [a, b] = (front ++ [a]) ++ [b] := by simp
  have start_ := h.loaded
  rw [split] at start_
  refine tuckSave (tail := []) fixed start_ rfl (by simp) (by simp) site trivial
    trivial fun v t h site at_ => ?_
  rw [← split] at h at_
  refine tuckInsert fixed (h.ready (by simp)) List.mem_cons_self shortB few site at_ fun v out cap x
    h site => ?_
  refine tuckFree fixed h shortB site trivial fun v h site => ?_
  exact result.going fixed v _ _ _ _ _ _ site (by simp [stackItems]) h.stage

end BtcLean.Impl.ISA.X86.Interpreter
