import BtcLean.Impl.ISA.X86.InterpreterDupCode
import BtcLean.Impl.ISA.X86.InterpreterTop

/-!
  # The temporary copy of the top element on x86-64

  Checked claims:
  * `dupCopy`: DUP first builds a vector in the frame with the contents of
    the top element. An empty element gets no block.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m heap : Memory} {fs old out t : Word} {E : EvalCall}
  {mine temp os : List (Word × Nat)} {k n c j room cap : Nat} {last : List UInt8}
  {rows : List StackRow} {row : StackRow} {post : State → Prop} {u v : State}

/-- The state in front of the comparison with the end of the outer block. -/
structure DupSite (fs : Word) (E : EvalCall) (stop full : Word) (n : Nat) (v : State) :
    Prop where
  /-- The program counter. -/
  pc : v.pc = dupTest n
  /-- The stack pointer. -/
  top : v.regs 4 = E.sp
  /-- The frame pointer. -/
  frame : v.regs 5 = E.sp + 1840#64
  /-- The script object. -/
  script : v.regs 12 = E.script
  /-- The thread base. -/
  tls : v.fsBase = fs
  /-- The direction flag is clear. -/
  direction : v.directionFlag = false
  /-- The size of the element. -/
  size : v.regs 14 = word n
  /-- An empty copy also leaves zero in this register. -/
  zero : n = 0 → v.regs 0 = 0
  /-- The end of the stack. -/
  stop : v.regs 3 = stop
  /-- The end of the outer block. -/
  full : v.regs 7 = full

/-- The contents of a temporary block survive stores in the frame. -/
theorem Stage.tempBytes (h : Stage H S base start E mine k m n old room last out cap rows temp)
    (fixed : EvalFixed p H lib S base start fs E) (keep : Changes (spots E.sp os) m heap)
    (fit : ∀ o ∈ os, (o.1 + 65760#64).toNat + o.2 ≤ 67616) (mem : (t, c) ∈ temp)
    (le : j ≤ c) (short : j < 2 ^ 64) :
    ShaReply.argument heap t (word j) = ShaReply.argument m t (word j) := by
  refine keep.argument ?_
  rw [Counts.value short]
  refine Clear.apart (r := (t, j)) fun r mem' => ?_
  exact (((h.tempAway mem).mono_right
    ((E.slots fit r mem').trans fixed.frame.inside)).mono (.head le)).symm

/-- A single byte is a range of length one. -/
theorem copied_byte {a b : Word} {bytes : List UInt8} (one : bytes.length = 1)
    (data : ShaReply.argument heap a (word bytes.length) = bytes) :
    ShaReply.argument (storeLE 1 heap b (readLE heap a 1)) b (word bytes.length) = bytes := by
  refine Eq.trans (slice_congr (by omega) fun i lt => ?_) data
  obtain rfl : i = 0 := by omega
  simp [storeLE, readLE, word]

/-- Storing the end of the contents completes the temporary vector. -/
private theorem heldVector (fixed : EvalFixed p H lib S base start fs E)
    (h : Stage H S base start E mine k m n old room last out cap rows (scriptBlocks t c))
    (first : readLE m (E.sp + 736#64) 8 = t) (stop : readLE m (E.sp + 752#64) 8 = t + word c)
    (null : c = 0 ↔ t = 0) (exact_ : c = row.bytes.length) (short : c ≤ 520)
    (data : ShaReply.argument m t (word row.bytes.length) = row.bytes) :
    ByteVector (storeLE 8 m (E.sp + 744#64) (t + word c)) (E.sp + 736#64) t c row.bytes ∧
      Stage H S base start E mine k (storeLE 8 m (E.sp + 744#64) (t + word c)) n old room last out
        cap rows (scriptBlocks t c) := by
  have keep : Changes (spots E.sp [(744#64, 8)]) m (storeLE 8 m (E.sp + 744#64) (t + word c)) := by
    spot_changes
  refine ⟨⟨?_, ?_, ?_, exact_.ge, by omega, null, ?_⟩,
    h.changes fixed keep (by decide) (by decide)⟩
  · x86_norm [first]
  · x86_norm [exact_]
  · x86_norm [stop]
  · by_cases none : c = 0
    · simp [ShaReply.argument, word,
        List.length_eq_zero_iff.mp (show row.bytes.length = 0 by omega)]
    · exact (h.tempBytes fixed keep (by decide) (by simp [blocks_some none]) exact_.ge
        (by omega)).trans data

/-- What follows the copy. -/
def Copied (p : Permissions) (H : Heap (Data p)) (lib : Library) (post : State → Prop)
    (S : Word × Nat) (base start : Memory) (fs : Word) (E : EvalCall)
    (mine : List (Word × Nat)) (k n : Nat) (old : Word) (room : Nat) (last : List UInt8)
    (out : Word) (cap : Nat) (rows : List StackRow) (bytes : List UInt8) : Prop :=
  ∀ v t, DupSite fs E (nextPlace out rows) (out + word (24 * cap)) bytes.length v →
    ByteVector v.mem (E.sp + 736#64) t bytes.length bytes →
    Stage H S base start E mine k v.mem n old room last out cap rows
      (scriptBlocks t bytes.length) → Served p lib post v

/-- The block of the temporary vector has been requested. -/
private theorem dupFilled (fixed : EvalFixed p H lib S base start fs E)
    (h : Stage H S base start E mine k u.mem n old room last out cap (rows ++ [row])
      (scriptBlocks t row.bytes.length))
    (site : EvalSite fs E (evalEntry + 6752) u) (size : u.regs 3 = word row.bytes.length)
    (block : u.regs 1 = t) (at_ : u.regs 13 = nextPlace out rows)
    (null : row.bytes.length = 0 ↔ t = 0)
    (next : Copied p H lib post S base start fs E mine k n old room last out cap (rows ++ [row])
      row.bytes) : Served p lib post u := by
  have linked := fixed.linked.work fixed.ses h.work
  have room' := fixed.frame.room fixed.ses (by decide)
  have vecAt : readLE u.mem (E.sp + 160#64) 8 = E.vec :=
    h.cells (160#64, 8, E.vec) (by simp [EvalCall.cells])
  have readVec : UserSpan p.readable E.vec 24 :=
    span_part fixed.ses.read fixed.inside (by decide : 24 < 2 ^ 47)
  obtain ⟨header, end_, few, source, away, short⟩ := h.top fixed
  have access (some : row.bytes.length ≠ 0) := h.topBytes fixed (by
    rintro eq; rw [eq] at some; exact some rfl)
  have mine_ (some : row.bytes.length ≠ 0) :
      (t, row.bytes.length) ∈ scriptBlocks t row.bytes.length := by simp [blocks_some some]
  have target (some : row.bytes.length ≠ 0) : UserSpan p.writable t row.bytes.length :=
    fixed.ses.writable h.work (r := (t, row.bytes.length)) ⟨_, List.mem_cons_of_mem _
      (List.mem_append_left _ (by simp [stageBlocks, blocks_some some])), .refl⟩
      (by dsimp only; omega)
  obtain ⟨pc, r, f, m, fsV⟩ := u
  obtain ⟨pcE, top, frame, script, tls, df⟩ := site
  dsimp only at *
  subst pcE tls
  obtain ⟨-, w, path, heap, keep, first, stop, rest⟩ := dupHold (f := f) (fs := fsV) linked room'
    top frame size block at_ vecAt readVec fixed.apart source away header.first header.last short
    (fun some => by simpa using (access some).1.field 0 1 (by omega))
    (fun some => by simpa using (target some).field 0 1 (by omega))
  refine .code path ?_
  have dfW := path.direction.trans df
  have staged := h.changes fixed keep (by decide) (by decide)
  have data := (staged.top fixed).1.data
  have finish (h1 : Memory) (staged' : Stage H S base start E mine k h1 n old room last out cap
        (rows ++ [row]) (scriptBlocks t row.bytes.length))
      (first' : readLE h1 (E.sp + 736#64) 8 = t)
      (stop' : readLE h1 (E.sp + 752#64) 8 = t + word row.bytes.length)
      (data' : ShaReply.argument h1 t (word row.bytes.length) = row.bytes) (z : State)
      (g : Nat → Word) (m1 : Memory) (script' : g 12 = E.script) (dfZ : z.directionFlag = false)
      (stack : readLE m1 (E.vec + 8#64) 8 = nextPlace out (rows ++ [row]) ∧
        readLE m1 (E.vec + 16#64) 8 = out + word (24 * cap))
      (tested : Tested fsV E.sp E.vec row.bytes.length g m1 z)
      (same : z.mem = storeLE 8 h1 (E.sp + 744#64) (t + word row.bytes.length)) :
      Served p lib post z := by
    obtain ⟨vector, stage⟩ := heldVector fixed staged' first' stop' null rfl short data'
    obtain ⟨pcZ, tlsZ, topZ, frameZ, scriptZ, sizeZ, zeroZ, stopZ, fullZ⟩ := tested
    exact next z t ⟨pcZ, topZ, frameZ, scriptZ.trans script', tlsZ, dfZ, sizeZ, zeroZ,
      stopZ.trans stack.1, fullZ.trans stack.2⟩ (same ▸ vector)
      (same ▸ stage)
  by_cases none : row.bytes.length = 0
  · simp only [none, ↓reduceIte] at rest
    have nil := List.length_eq_zero_iff.mp none
    refine finish heap staged first stop (by simp [nil, ShaReply.argument, word]) w r m script dfW
      ⟨h.stack.last, h.stack.stop⟩ (none.symm ▸ rest.1) (rest.2.trans ?_)
    rw [none]
    exact congrArg _ (BitVec.add_zero t).symm
  have own := mine_ none
  have slotKept (h1 : Memory) (os : List (Word × Nat))
      (keep' : Changes ((t, row.bytes.length) :: spots E.sp os) heap h1)
      (gap : ∀ o ∈ os, SlotsApart o (736#64, 24)) (o : Word) (fit : o.toNat + 8 ≤ 24) :
      readLE h1 (E.sp + 736#64 + o) 8 = readLE heap (E.sp + 736#64 + o) 8 := by
    have part : Part (E.sp + 736#64 + o, 8) (E.sp + 736#64, 24) :=
      Part.at_ (s := (E.sp + 736#64, 24)) o 8 fit
    refine keep'.read (Clear.apart (r := (E.sp + 736#64 + o, 8)) (List.forall_mem_cons.mpr
      ⟨((h.tempAway own).mono_right (fixed.frame.slot 736#64 24 (by decide))).mono_right part, ?_⟩))
    intro q mem
    obtain ⟨z, own', rfl⟩ := List.mem_map.mp mem
    exact (gap z own').spots.mono_right part
  have finish' (h1 : Memory) (os : List (Word × Nat))
      (keep' : Changes ((t, row.bytes.length) :: spots E.sp os) heap h1)
      (gap : ∀ o ∈ os, SlotsApart o (736#64, 24)) := by
    have one := slotKept h1 os keep' gap 0#64 (by decide)
    have two := slotKept h1 os keep' gap 16#64 (by decide)
    rw [BitVec.add_zero] at one
    rw [BitVec.add_assoc] at two
    exact And.intro (one.trans first) (two.trans stop)
  by_cases one : row.bytes.length = 1
  · simp only [one, one_ne_zero, ↓reduceIte] at rest
    have keep' : Changes ((t, row.bytes.length) :: spots E.sp []) heap
        (storeLE 1 heap t (readLE heap row.ptr 1)) :=
      .store (off := 0) List.mem_cons_self (by omega) (by simp) _ _
    obtain ⟨first', stop'⟩ := finish' _ [] keep' (by simp)
    refine finish _ ?_ first' stop' (copied_byte one data) w r m script dfW
      ⟨h.stack.last, h.stack.stop⟩ (one.symm ▸ rest.1) (rest.2.trans (by rw [one]))
    rw [blocks_some none] at staged ⊢
    exact staged.fill fixed keep' (by simp) (by simp)
  simp only [none, one, ↓reduceIte] at rest
  obtain ⟨call, dst, from_, count⟩ := rest
  have linkKeep : Changes (spots E.sp [(18446744073709551608#64, 8)]) heap w.mem :=
    link_changes call
  have stage := staged.changes fixed linkKeep (by decide) (by decide)
  rw [blocks_some none] at stage
  refine stage.copy fixed call dfW (by decide) (by omega) dst from_ count (access none).1
    (access none).2 fun v siteV block' keepV dataV stageV => ?_
  have linkedV := fixed.linked.work fixed.ses stageV.work
  have both : Changes ((t, row.bytes.length) :: spots E.sp [(18446744073709551608#64, 8),
      (18446744073709547512#64, 4096)]) heap v.mem := by
    refine Changes.trans (linkKeep.parts fun q mem => ⟨q, ?_, .refl⟩)
      (keepV.parts fun q mem => ⟨q, ?_, .refl⟩)
    · simp only [spots, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
        or_false] at mem ⊢
      exact .inr (.inl mem)
    · simp only [spots, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
        or_false] at mem ⊢
      exact mem.imp_right .inr
  obtain ⟨first', stop'⟩ := finish' _ _ both (by decide)
  have whole := dataV.trans (stage.top fixed).1.data
  have vecV : readLE v.mem (E.sp + 160#64) 8 = E.vec :=
    stageV.cells (160#64, 8, E.vec) (by simp [EvalCall.cells])
  obtain ⟨pcV, rV, fV, mV, fsW⟩ := v
  obtain ⟨pcE, topV, keptV, tlsV, dfV⟩ := siteV
  dsimp only at *
  subst pcE tlsV
  rw [calleeSaved_all] at keptV
  simp only [put_apply, Nat.reduceEqDiff, ↓reduceIte] at keptV
  obtain ⟨-, z, pathZ, tested, same⟩ := dupHeld (r := rV) (f := fV) (fs := fsW) linkedV room' topV
    (keptV.2.1.trans frame) keptV.2.2.2.2.1 block' none vecV readVec fixed.apart
  exact .code pathZ (finish _ (by rw [blocks_some none]; exact stageV) first' stop' whole z rV mV
    (keptV.2.2.1.trans script) (pathZ.direction.trans dfV) ⟨stageV.stack.last, stageV.stack.stop⟩
    tested same)

/-- DUP copies the top element to a temporary vector. -/
theorem dupCopy (fixed : EvalFixed p H lib S base start fs E)
    (h : Stage H S base start E mine (k + 1) u.mem n old room last out cap (rows ++ [row]) [])
    (site : EvalSite fs E (evalEntry + 6656) u)
    (next : Copied p H lib post S base start fs E mine k n old room last out cap (rows ++ [row])
      row.bytes) : Served p lib post u := by
  have linked := fixed.linked.work fixed.ses h.work
  have room' := fixed.frame.room fixed.ses (by decide)
  have vecAt : readLE u.mem (E.sp + 160#64) 8 = E.vec :=
    h.cells (160#64, 8, E.vec) (by simp [EvalCall.cells])
  have readVec : UserSpan p.readable E.vec 24 :=
    span_part fixed.ses.read fixed.inside (by decide : 24 < 2 ^ 47)
  obtain ⟨header, end_, few, source, away, short⟩ := h.top fixed
  obtain ⟨pc, r, f, m, fsV⟩ := u
  obtain ⟨pcE, top, frame, script, tls, df⟩ := site
  dsimp only at *
  subst pcE tls
  obtain ⟨-, w, path, heap, keep, rest⟩ := dupEnter (f := f) (fs := fsV) linked room' top frame
    vecAt readVec h.stack.first end_ rfl few source away header.first header.last short
  refine .code path ?_
  have dfW := path.direction.trans df
  by_cases none : row.bytes.length = 0
  · simp only [none, ↓reduceIte] at rest
    obtain ⟨pcW, tlsW, topW, keptW, block, same⟩ := rest
    rw [calleeSaved_all] at keptW
    simp only [put_apply, Nat.reduceEqDiff, ↓reduceIte] at keptW
    refine dupFilled (t := 0) fixed ?_ ⟨pcW, topW, keptW.2.1.trans frame, keptW.2.2.1.trans script,
      tlsW, dfW⟩ (by rw [none]; exact keptW.1) block keptW.2.2.2.1 (by simp [none]) next
    rw [same, none]
    exact (h.changes fixed keep (by decide) (by decide)).fewer
  · simp only [none, ↓reduceIte] at rest
    obtain ⟨call, count⟩ := rest
    have stage : Stage H S base start E mine (k + 1) w.mem n old room last out cap (rows ++ [row])
        [] := (h.changes fixed keep (by decide) (by decide)).changes fixed (link_changes call)
          (by decide) (by decide)
    refine stage.create fixed call dfW (by decide) count (by omega) (by unfold heapLimit; omega)
      fun v siteV nonnull _ stage => ?_
    have linkedV := fixed.linked.work fixed.ses stage.work
    obtain ⟨pcV, rV, fV, mV, fsW⟩ := v
    obtain ⟨pcE, topV, keptV, tlsV, dfV⟩ := siteV
    dsimp only at *
    subst pcE tlsV
    obtain ⟨-, x, pathX, pcX, tlsX, blockX, keptX, same⟩ :=
      dupMoved (r := rV) (f := fV) (fs := fsW) linkedV
    rw [calleeSaved_all] at keptV
    simp only [put_apply, Nat.reduceEqDiff, ↓reduceIte] at keptV
    refine .code pathX (dupFilled (t := rV 0) fixed ?_ ⟨pcX, (keptX 4 (by decide)).trans topV,
      ((keptX 5 (by decide)).trans keptV.2.1).trans frame,
      ((keptX 12 (by decide)).trans keptV.2.2.1).trans script, tlsX, pathX.direction.trans dfV⟩
      ((keptX 3 (by decide)).trans keptV.1) blockX ((keptX 13 (by decide)).trans keptV.2.2.2.1)
      ⟨fun eq => absurd eq none, fun eq => absurd eq nonnull⟩ next)
    rw [same, blocks_some none]
    exact stage

end BtcLean.Impl.ISA.X86.Interpreter
