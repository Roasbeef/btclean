import BtcLean.Impl.ISA.RV64.CoreEvalDupCode
import BtcLean.Impl.ISA.RV64.CoreEvalTemp
import BtcLean.Impl.ISA.RV64.CoreEvalTop

/-!
  # The temporary copy of the top element on RV64

  Checked claims:
  * `dupCopy`: DUP first builds a vector in the frame with the contents of
    the top element. An empty element gets no block.
-/

namespace BtcLean.Impl.ISA.RV64.CoreEval

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE put_apply DisjointRead)
open BtcLean.Impl.ISA.Core
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (saved)
open CoreSpend
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base start m heap : Memory} {cell old out t : Word} {E : EvalCall}
  {mine temp os : List (Word × Nat)} {k n c j room cap : Nat} {last : List UInt8}
  {rows : List StackRow} {row : StackRow} {post : State → Prop} {u : State}

/-- The state in front of the comparison with the end of the outer block. -/
structure DupSite (E : EvalCall) (stop full : Word) (n : Nat) (v : State) : Prop where
  /-- The program counter. -/
  pc : v.pc = dupTest n
  /-- The local variables. -/
  hold : EvalHold E v.regs
  /-- The size of the element. -/
  size : v.regs 20 = word n
  /-- An empty copy also leaves zero in this register. -/
  zero : n = 0 → v.regs 14 = 0
  /-- The end of the stack. -/
  stop : v.regs 26 = stop
  /-- The end of the outer block. -/
  full : v.regs 13 = full

/-- The contents of a temporary block survive stores in the frame. -/
theorem Stage.tempBytes (h : Stage H S base start E mine k m n old room last out cap rows temp)
    (fixed : EvalFixed p H lib S base start cell E) (keep : Changes (spots E.sp os) m heap)
    (fit : ∀ o ∈ os, (o.1 + 65776#64).toNat + o.2 ≤ 67520) (mem : (t, c) ∈ temp)
    (le : j ≤ c) (short : j < 2 ^ 64) :
    ShaReply.argument heap t (word j) = ShaReply.argument m t (word j) := by
  refine keep.argument ?_
  rw [X86.Counts.value short]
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
private theorem heldVector (fixed : EvalFixed p H lib S base start cell E)
    (h : Stage H S base start E mine k m n old room last out cap rows (scriptBlocks t c))
    (first : readLE m (E.sp + 648#64) 8 = t) (stop : readLE m (E.sp + 664#64) 8 = t + word c)
    (null : c = 0 ↔ t = 0) (exact_ : c = row.bytes.length) (short : c ≤ 520)
    (data : ShaReply.argument m t (word row.bytes.length) = row.bytes) :
    ByteVector (storeLE 8 m (E.sp + 656#64) (t + word c)) (E.sp + 648#64) t c row.bytes ∧
      Stage H S base start E mine k (storeLE 8 m (E.sp + 656#64) (t + word c)) n old room last out
        cap rows (scriptBlocks t c) := by
  have keep : Changes (spots E.sp [(656#64, 8)]) m (storeLE 8 m (E.sp + 656#64) (t + word c)) :=
    .store (off := 0) List.mem_cons_self (by decide) (by simp) _ _
  refine ⟨⟨?_, ?_, ?_, exact_.ge, by omega, null, ?_⟩,
    h.changes fixed keep (by decide) (by decide)⟩
  · rv_norm [first]
  · rv_norm [exact_]
  · rv_norm [stop]
  · by_cases none : c = 0
    · simp [ShaReply.argument, word,
        List.length_eq_zero_iff.mp (show row.bytes.length = 0 by omega)]
    · exact (h.tempBytes fixed keep (by decide) (by simp [blocks_some none]) exact_.ge
        (by omega)).trans data

/-- What follows the copy. -/
def Copied (p : Permissions) (H : Heap (Data p)) (lib : Library) (post : State → Prop)
    (S : Word × Nat) (base start : Memory) (E : EvalCall)
    (mine : List (Word × Nat)) (k n : Nat) (old : Word) (room : Nat) (last : List UInt8)
    (out : Word) (cap : Nat) (rows : List StackRow) (bytes : List UInt8) : Prop :=
  ∀ v t, DupSite E (nextPlace out rows) (out + word (24 * cap)) bytes.length v →
    ByteVector v.mem (E.sp + 648#64) t bytes.length bytes →
    Stage H S base start E mine k v.mem n old room last out cap rows
      (scriptBlocks t bytes.length) → Served p lib post v

/-- The block of the temporary vector has been requested. -/
private theorem dupFilled (fixed : EvalFixed p H lib S base start cell E)
    (h : Stage H S base start E mine k u.mem n old room last out cap (rows ++ [row])
      (scriptBlocks t row.bytes.length))
    (site : EvalSite E (evalEntry + 4674) u) (size : u.regs 20 = word row.bytes.length)
    (block : u.regs 15 = t) (at_ : u.regs 8 = nextPlace out rows)
    (null : row.bytes.length = 0 ↔ t = 0)
    (next : Copied p H lib post S base start E mine k n old room last out cap (rows ++ [row])
      row.bytes) : Served p lib post u := by
  have linked := fixed.linked.work fixed.ses h.work
  have room' := fixed.frame.room fixed.ses
  have readVec := span_part fixed.ses.read fixed.inside ⟨_, fixed.ses.last⟩
  obtain ⟨header, end_, few, source, away, short⟩ := h.top fixed
  have access (some : row.bytes.length ≠ 0) := h.topBytes fixed (by
    rintro eq; rw [eq] at some; exact some rfl)
  have mine_ (some : row.bytes.length ≠ 0) :
      (t, row.bytes.length) ∈ scriptBlocks t row.bytes.length := by simp [blocks_some some]
  have target (some : row.bytes.length ≠ 0) : Span p.writable t row.bytes.length :=
    fixed.ses.writable h.work (r := (t, row.bytes.length)) ⟨_, List.mem_cons_of_mem _
      (List.mem_append_left _ (by simp [stageBlocks, blocks_some some])), .refl⟩
  obtain ⟨pc, r, m⟩ := u
  obtain ⟨pcE, hold⟩ := site
  dsimp only at *
  subst pcE
  obtain ⟨w, path, heap, keep, first, stop, rest⟩ := dupHold linked room' hold readVec
    fixed.vecEven size block at_ fixed.apart source (place_even h.even rows) away header.first
    header.last short
    (fun some => ⟨Nat.mod_one _, by simpa using (access some).1.field 0 1 (by omega)⟩)
    (fun some => ⟨Nat.mod_one _, by simpa using (target some).field 0 1 (by omega)⟩)
  refine .code path ?_
  have staged := h.changes fixed keep (by decide) (by decide)
  have data := (staged.top fixed).1.data
  have finish (h1 : Memory) (staged' : Stage H S base start E mine k h1 n old room last out cap
        (rows ++ [row]) (scriptBlocks t row.bytes.length))
      (first' : readLE h1 (E.sp + 648#64) 8 = t)
      (stop' : readLE h1 (E.sp + 664#64) 8 = t + word row.bytes.length)
      (data' : ShaReply.argument h1 t (word row.bytes.length) = row.bytes) (z : State)
      (m1 : Memory)
      (stack : readLE m1 (E.vec + 8#64) 8 = nextPlace out (rows ++ [row]) ∧
        readLE m1 (E.vec + 16#64) 8 = out + word (24 * cap))
      (tested : Tested E row.bytes.length m1 z)
      (same : z.mem = storeLE 8 h1 (E.sp + 656#64) (t + word row.bytes.length)) :
      Served p lib post z := by
    obtain ⟨vector, stage⟩ := heldVector fixed staged' first' stop' null rfl short data'
    obtain ⟨pcZ, holdZ, sizeZ, zeroZ, stopZ, fullZ⟩ := tested
    exact next z t ⟨pcZ, holdZ, sizeZ, zeroZ, stopZ.trans stack.1, fullZ.trans stack.2⟩
      (same ▸ vector) (same ▸ stage)
  by_cases none : row.bytes.length = 0
  · simp only [none, ↓reduceIte] at rest
    have nil := List.length_eq_zero_iff.mp none
    refine finish heap staged first stop (by simp [nil, ShaReply.argument, word]) w m
      ⟨h.stack.last, h.stack.stop⟩ (none.symm ▸ rest.1) (rest.2.trans ?_)
    rw [none]
    exact congrArg _ (BitVec.add_zero t).symm
  have own := mine_ none
  have finish' (h1 : Memory) (os : List (Word × Nat))
      (keep' : Changes ((t, row.bytes.length) :: spots E.sp os) heap h1)
      (gap : ∀ o ∈ os, SlotsApart o (648#64, 24)) := by
    have slotKept (o : Word) (fit : o.toNat + 8 ≤ 24) :
        readLE h1 (E.sp + 648#64 + o) 8 = readLE heap (E.sp + 648#64 + o) 8 := by
      have part : Part (E.sp + 648#64 + o, 8) (E.sp + 648#64, 24) :=
        Part.at_ (s := (E.sp + 648#64, 24)) o 8 fit
      refine keep'.read (Clear.apart (r := (E.sp + 648#64 + o, 8)) (List.forall_mem_cons.mpr
        ⟨((h.tempAway own).mono_right (fixed.frame.slot 648#64 24 (by decide))).mono_right part,
          ?_⟩))
      intro q mem
      obtain ⟨z, own', rfl⟩ := List.mem_map.mp mem
      exact (gap z own').spots.mono_right part
    have one := slotKept 0#64 (by decide)
    have two := slotKept 16#64 (by decide)
    rw [BitVec.add_zero] at one
    rw [BitVec.add_assoc] at two
    exact And.intro (one.trans first) (two.trans stop)
  by_cases one : row.bytes.length = 1
  · simp only [one, one_ne_zero, ↓reduceIte] at rest
    have keep' : Changes ((t, row.bytes.length) :: spots E.sp []) heap
        (storeLE 1 heap t (readLE heap row.ptr 1)) :=
      .store (off := 0) List.mem_cons_self (by omega) (by simp) _ _
    obtain ⟨first', stop'⟩ := finish' _ [] keep' (by simp)
    refine finish _ ?_ first' stop' (copied_byte one data) w m
      ⟨h.stack.last, h.stack.stop⟩ (one.symm ▸ rest.1) (rest.2.trans (by rw [one]))
    rw [blocks_some none] at staged ⊢
    exact staged.fill fixed keep' (by simp) (by simp)
  simp only [none, one, ↓reduceIte] at rest
  obtain ⟨holdW, sizeW, same, pcW, link, dst, from_, count⟩ := rest
  rw [← same] at first stop staged data
  rw [blocks_some none] at staged
  refine staged.copy fixed ⟨pcW, rfl, link, holdW.all.1, fun _ _ => rfl⟩ (by decide) (by omega) dst
    from_ count (access none).1 (access none).2 fun v siteV block' keepV dataV stageV => ?_
  have linkedV := fixed.linked.work fixed.ses stageV.work
  obtain ⟨first', stop'⟩ := finish' _ _ (same ▸ keepV) (by decide)
  have whole := dataV.trans data
  obtain ⟨z, pathZ, tested, eq⟩ := dupHeld linkedV room' (holdW.back siteV) readVec fixed.vecEven
    ((siteV.kept 20 (by simp [saved])).trans sizeW) block' none
  rw [← siteV.pc] at pathZ
  exact .code pathZ (finish _ (by rw [blocks_some none]; exact stageV) first' stop' whole z v.mem
    ⟨stageV.stack.last, stageV.stack.stop⟩ tested eq)

/-- DUP copies the top element to a temporary vector. -/
theorem dupCopy (fixed : EvalFixed p H lib S base start cell E)
    (h : Stage H S base start E mine (k + 1) u.mem n old room last out cap (rows ++ [row]) [])
    (site : EvalSite E (evalEntry + 4600) u)
    (next : Copied p H lib post S base start E mine k n old room last out cap (rows ++ [row])
      row.bytes) : Served p lib post u := by
  have linked := fixed.linked.work fixed.ses h.work
  have room' := fixed.frame.room fixed.ses
  have readVec := span_part fixed.ses.read fixed.inside ⟨_, fixed.ses.last⟩
  obtain ⟨header, end_, few, source, away, short⟩ := h.top fixed
  obtain ⟨pc, r, m⟩ := u
  obtain ⟨pcE, hold⟩ := site
  dsimp only at *
  subst pcE
  obtain ⟨w, path, keep, holdW, regs, rest⟩ := dupEnter linked room' hold readVec fixed.vecEven
    h.stack.first end_ rfl few source (place_even h.even rows) header.first header.last short
  refine .code path ?_
  have stage := h.changes fixed keep (by decide) (by decide)
  simp only [Regs, List.forall_mem_cons] at regs
  obtain ⟨r8, r20, -⟩ := regs
  by_cases none : row.bytes.length = 0
  · simp only [none, ↓reduceIte] at rest
    refine dupFilled (t := 0) fixed ?_ ⟨rest.1, holdW⟩ r20 rest.2 r8 (by simp [none]) next
    rw [none]
    exact stage.fewer
  · simp only [none, ↓reduceIte] at rest
    obtain ⟨pcW, link, count⟩ := rest
    refine stage.create fixed ⟨pcW, rfl, link, holdW.all.1, fun _ _ => rfl⟩ (by decide) count
      (by omega) (by unfold heapLimit; omega) fun v siteV nonnull _ stage => ?_
    obtain ⟨x, pathX, eq⟩ := dupMoved (r := v.regs) (fixed.linked.work fixed.ses stage.work)
    rw [← siteV.pc] at pathX
    refine .code pathX ?_
    rw [eq]
    refine dupFilled (t := v.regs 10) fixed ?_ ⟨rfl, (holdW.back siteV).keep
      (by simp [evalKept, put_apply])⟩
      (by simpa [put_apply] using (siteV.kept 20 (by simp [saved])).trans r20)
      (by simp [put_apply]) (by simpa [put_apply] using (siteV.kept 8 (by simp [saved])).trans r8)
      ⟨fun eq => absurd eq none, fun eq => absurd eq nonnull⟩ next
    rw [blocks_some none]
    exact stage

end BtcLean.Impl.ISA.RV64.CoreEval
