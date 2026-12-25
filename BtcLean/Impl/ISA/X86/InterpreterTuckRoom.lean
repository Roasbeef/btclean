import BtcLean.Impl.ISA.X86.InterpreterCopy
import BtcLean.Impl.ISA.X86.InterpreterRetopLoaded
import BtcLean.Impl.ISA.X86.InterpreterTuckRoomCode
import BtcLean.Impl.ISA.X86.InterpreterTuckShiftCode

/-!
  # The insertion of OP_TUCK with room on x86-64

  Checked claims:
  * `tuckRoom`: if the outer block has room, the code copies the vector in
    the frame to a new block, moves the two top headers and writes the header
    of the copy below them.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open StackBlock (spots)

set_option maxRecDepth 65536

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m0 : Memory} {fs old out t b : Word} {E : EvalCall}
  {mine : List (Word × Nat)} {k n room cap : Nat} {last bytes : List UInt8}
  {front : List StackRow} {x y : StackRow} {vs : List Spare} {g : Nat → Word}
  {u : State} {post : State → Prop}

/-- What follows the insertion. -/
def TuckDone (p : Permissions) (H : Heap (Data p)) (lib : Library) (post : State → Prop)
    (S : Word × Nat) (base start : Memory) (fs : Word) (E : EvalCall)
    (mine : List (Word × Nat)) (k n : Nat) (old : Word) (room : Nat) (last : List UInt8)
    (front : List StackRow) (x y : StackRow) (vs : List Spare) (bytes : List UInt8) : Prop :=
  ∀ v out cap b, Loaded H S base start E mine k v.mem n old room last out cap
    (front ++ [⟨b, bytes.length, bytes⟩, x, y]) vs [] →
    EvalSite fs E (evalEntry + 6161) v → Served p lib post v

/-- The new block is filled. The headers move. -/
theorem tuckMoved (fixed : EvalFixed p H lib S base start fs E)
    (h : Loaded H S base start E mine k u.mem n old room last out cap (front ++ [x, y]) vs
      (scriptBlocks b bytes.length))
    (held : RowHeld u.mem ⟨b, bytes.length, bytes⟩) (short : bytes.length ≤ 520)
    (some : front.length + 2 < cap)
    (frame : g 5 = E.sp + 1840#64) (script : g 12 = E.script)
    (second : g 14 = out + word (24 * front.length))
    (site : Reached fs E.sp (tuckRegs g b bytes.length) 8725 u.mem u) (block : u.regs 1 = b)
    (df : u.directionFlag = false)
    (next : TuckDone p H lib post S base start fs E mine k n old room last front x y vs bytes) :
    Served p lib post u := by
  have body := h.stage.body fixed
  have len : (front ++ [x, y]).length = front.length + 2 := by simp
  rw [len] at body
  have headX := h.stage.headers (i := front.length) (by omega)
  have headY := h.stage.headers (i := front.length + 1) (by omega)
  simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero] at headX
  simp only [List.getElem_append_right (Nat.le_add_right _ 1), Nat.add_sub_cancel_left,
    List.getElem_cons_succ, List.getElem_cons_zero] at headY
  rw [Nat.mul_add, ← Counts.add, ← BitVec.add_assoc] at headY
  obtain ⟨pcU, r, f, m, fsU⟩ := u
  obtain ⟨pcE, tls, top, kept, -⟩ := site
  dsimp only at *
  subst pcE tls
  split_regs kept tuckRegs
  obtain ⟨q3, q5, q12, q13, q14, q15⟩ := kept
  obtain ⟨-, v, path, keep, one, two, three, end_, pcV, topV, frameV, scriptV, tlsV⟩ :=
    tuckShift (f := f) body some top (q5.trans frame) rfl (q14.trans second) q13 q3 block headX
      headY
  refine .code path (next v out cap b ?_ ⟨pcV, topV, frameV, scriptV.trans (q12.trans script),
    tlsV, path.direction.trans df⟩)
  refine h.retop (j := 3) (os := [(48#64, 16)]) fixed (by omega) (by omega) rfl keep (by decide)
    (by decide) (by decide) (fun i lt => ?_) (fun row mem => ?_) ?_ (by simp) (fun row mem => ?_) ?_
  · match i, lt with
    | 0, _ => simpa [HeaderOf, Three, word] using one
    | 1, _ => exact two
    | 2, _ => exact three
  · rcases List.mem_cons.mp mem with rfl | mem
    · exact held
    · exact h.stage.holds row (List.mem_append_right _ mem)
  · rw [end_, Nat.mul_add, ← Counts.add, ← BitVec.add_assoc]
    rfl
  · rcases List.mem_cons.mp mem with rfl | mem
    · exact short
    · exact h.stage.short row (List.mem_append_right _ mem)
  · simp only [rowBlocks, List.flatMap_cons, List.append_nil, StackRow.blocks]
    exact List.perm_append_comm

/-- The code after the test copies the contents of the vector to a new block. -/
theorem tuckRoom (fixed : EvalFixed p H lib S base start fs E)
    (h : Loaded H S base start E mine (k + 1) u.mem n old room last out cap (front ++ [x, y]) vs
      []) (mem : ⟨832#64, t, bytes⟩ ∈ vs) (short : bytes.length ≤ 520)
    (some : front.length + 2 < cap) (frame : g 5 = E.sp + 1840#64) (script : g 12 = E.script)
    (at_ : g 14 = out + word (24 * front.length) ∧ g 3 = word bytes.length ∧
      (bytes.length = 0 → g 13 = 0))
    (req : Requested fs E.sp g 8725 8678 bytes.length m0 u) (df : u.directionFlag = false)
    (next : TuckDone p H lib post S base start fs E mine k n old room last front x y vs bytes) :
    Served p lib post u := by
  obtain ⟨second, size, zero⟩ := at_
  by_cases none : bytes.length = 0
  · rw [Requested, ite_eq_left none] at req
    obtain ⟨site, block⟩ := req
    have nil := List.length_eq_zero_iff.mp none
    refine tuckMoved (b := 0) fixed ?_ ⟨le_rfl, by dsimp only; omega, by simp [none], ?_⟩ short some
      frame script second ⟨site.pc, site.tls, site.top, fun j own => ?_, rfl⟩ block df next
    · rw [none, scriptBlocks_none]
      exact h.fewer
    · simp [nil, ShaReply.argument, word]
    · rw [site.kept j own, none]
      by_cases j3 : j = 3
      · subst j3
        simp [tuckRegs, put_apply, size, none]
      · by_cases j13 : j = 13
        · subst j13
          simp [tuckRegs, put_apply, zero none, word]
        · simp [tuckRegs, put_apply, j3, j13]
  rw [Requested, ite_eq_right none] at req
  obtain ⟨call, count⟩ := req
  refine h.create fixed call df (by decide) count (by omega) (by unfold heapLimit; omega)
    fun v site nonnull _ h1 => ?_
  have s : Source E out (front ++ [x, y]) vs (E.sp + 832#64) t bytes := .inr ⟨_, mem, rfl, rfl, rfl⟩
  have linked := fixed.linked.work fixed.ses h1.stage.work
  obtain ⟨begin_, end_, data, access⟩ := h1.source fixed s short
  obtain ⟨from_, -⟩ := access none
  have into : UserSpan p.writable (v.regs 0) bytes.length :=
    fixed.ses.writable h1.stage.work (r := (v.regs 0, bytes.length)) ⟨_, List.mem_cons_of_mem _
      (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _
        List.mem_cons_self))), .refl⟩ (by dsimp only; omega)
  obtain ⟨pcV, r, f, m, fsV⟩ := v
  obtain ⟨pcE, topV, keptV, tlsV, dfV⟩ := site
  dsimp only at *
  subst pcE tlsV
  rw [BitVec.add_assoc] at end_
  have blocks := blocks_some (ptr := r 0) none
  obtain ⟨-, w, path, rest⟩ := tuckGot (f := f) (fs := fsV) linked
    (fixed.frame.room fixed.ses (by decide)) topV frame size keptV rfl none short begin_ end_
    (by simpa using from_.field 0 1 (by omega)) (by simpa using into.field 0 1 (by omega))
  refine .code path ?_
  have dfW := path.direction.trans dfV
  by_cases one : bytes.length = 1
  · rw [ite_eq_left one] at rest
    obtain ⟨site, block⟩ := rest
    have byte : Changes [(r 0, bytes.length)] m (storeLE 1 m (r 0) (readLE m t 1)) := by
      simpa using Changes.store (rs := [(r 0, bytes.length)]) (off := 0) List.mem_cons_self
        (by omega) (by simp) m (readLE m t 1)
    refine tuckMoved fixed (b := r 0) ?_ ⟨le_rfl, by dsimp only; omega,
      ⟨fun eq => absurd eq none, fun eq => absurd eq nonnull⟩, ?_⟩ short some frame script
      second ⟨site.pc, site.tls, site.top, site.kept, rfl⟩ block dfW next
    · rw [site.mem, blocks]
      exact h1.fill fixed (byte.mono (by simp))
    · rw [site.mem]
      exact copied_byte one data
  rw [ite_eq_right one] at rest
  obtain ⟨call, dst, src, count⟩ := rest
  have link : Changes (spots E.sp callSlots) m w.mem := (link_changes call).parts
    (List.forall_mem_singleton.mpr ⟨_, List.mem_cons_self, .offsets (by decide)⟩)
  have h2 := h1.calls fixed link
  obtain ⟨-, -, data2, access2⟩ := h2.source fixed s short
  obtain ⟨read, away⟩ := access2 none
  refine h2.stage.copy fixed call dfW (by decide) (by omega) dst src count read away
    fun z siteZ block keepZ dataZ _ => ?_
  have wide : Changes ((r 0, bytes.length) :: spots E.sp callSlots) w.mem z.mem :=
    keepZ.parts (List.forall_mem_cons.mpr ⟨⟨_, List.mem_cons_self, .refl⟩,
      List.forall_mem_singleton.mpr ⟨_, List.mem_cons_of_mem _ List.mem_cons_self,
        .head (by decide)⟩⟩)
  have h3 := h2.fill fixed wide
  have linkedZ := fixed.linked.work fixed.ses h3.stage.work
  obtain ⟨pcZ, rZ, fZ, mZ, fsZ⟩ := z
  obtain ⟨pcE, topZ, keptZ, tlsZ, dfZ⟩ := siteZ
  dsimp only at *
  subst pcE tlsZ
  obtain ⟨-, a, pathA, siteA, blockA⟩ := tuckBack (f := fZ) (fs := fsZ) linkedZ topZ keptZ block
  refine .code pathA (tuckMoved fixed (b := r 0) ?_ ⟨le_rfl, by dsimp only; omega,
    ⟨fun eq => absurd eq none, fun eq => absurd eq nonnull⟩, ?_⟩ short some frame script second
    ⟨siteA.pc, siteA.tls, siteA.top, siteA.kept, rfl⟩ blockA (pathA.direction.trans dfZ) next)
  · rw [siteA.mem, blocks]
    exact h3
  · rw [siteA.mem]
    exact dataZ.trans data2

end BtcLean.Impl.ISA.X86.Interpreter
