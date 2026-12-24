import BtcLean.Impl.ISA.Spend.CheckSigRule
import BtcLean.Impl.ISA.X86.CheckSigBodyCalls
import BtcLean.Impl.ISA.X86.CheckSigDelete
import BtcLean.Impl.ISA.X86.CheckSigPush

/-!
  # The script code that x86-64 EvalChecksig commits to

  A legacy script loses every push of the checked signature. The witness
  version zero script is used as it is. Both paths meet at +648.

  Checked claims:
  * The script object holds the reference script code of the version.
  * The helper's frame survives, and the pushed signature is freed.
-/

namespace BtcLean.Impl.ISA.X86.CheckSig

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Script (SigVersion)
open StackBlock (spots)

variable {p : Permissions} {H : Heap (Data p)} {lib : Library} {S : Word × Nat}
  {base m heap : Memory} {fs sp back checker data vec ptr err : Word} {rs mine : List (Word × Nat)}
  {k cap : Nat} {g q : Nat → Word} {u : State} {post : State → Prop} {code sig : List UInt8}
  {flags : Script.Flags} {version : SigVersion} {vecSig : Word}

/-- The words that the helper's epilogue reads. -/
def bodySaved (g : Nat → Word) (guard : Word) : List (Word × Word) :=
  [(120, guard), (136, g 3), (144, g 5), (152, g 12), (160, g 13), (168, g 14), (176, g 15)]

/-- What the memory satisfies between two calls of the helper. -/
structure HelperMemory (H : Heap (Data p)) (S : Word × Nat) (base : Memory)
    (mine : List (Word × Nat)) (k : Nat) (g : Nat → Word) (sp fs checker data : Word) (cap : Nat)
    (code : List UInt8) (m : Memory) : Prop where
  /-- The storage in use. -/
  work : HeapWork H S base m (scriptBlocks data cap ++ mine) k
  /-- The script code. -/
  script : HeapScript m (sp + 48#64) data cap code
  /-- The checker object. -/
  checker : readLE m sp 8 = checker
  /-- The caller's registers and the guard. -/
  saved : Slots m sp (bodySaved g (readLE base (fs + 40#64) 8))

/-- The frame of the helper survives steps that miss its slots. -/
theorem HelperMemory.keeps
    (h : HelperMemory H S base mine k g sp fs checker data cap code m)
    (frame : StackFrame S 65536 184 sp) (keep : H.Keeps rs m heap)
    (gap : Clear rs sp 8) (gap2 : Clear rs (sp + 120#64) 64) :
    readLE heap sp 8 = checker ∧ Slots heap sp (bodySaved g (readLE base (fs + 40#64) 8)) := by
  have own (o : Word) (n : Nat) (fit : (o + BitVec.ofNat 64 65536).toNat + n ≤ 65536 + 184) :
      H.Owned m (sp + o) n := h.work.owned (r := (sp + o, n)) ⟨S, by simp, frame.slot o n fit⟩
  have own0 := own 0 8 (by decide)
  rw [show sp + 0 = sp from BitVec.add_zero sp] at own0
  exact ⟨(keep.read own0 gap).trans h.checker,
    h.saved.keeps keep (lo := 120) (n := 64) (own _ _ (by decide)) gap2 (by simp [bodySaved])⟩

/-- A range that may change while the helper's record stays valid. -/
structure Beside (sp data : Word) (cap : Nat) (r : Word × Nat) : Prop where
  /-- The checker slot. -/
  low : Apart r (sp, 8)
  /-- The saved registers. -/
  high : Apart r (sp + 120#64, 64)
  /-- The script object. -/
  object : Apart r (sp + 48#64, 32)
  /-- The script's block. -/
  block : ∀ b ∈ scriptBlocks data cap, Apart r b

/-- Other slots of the frame are such ranges. -/
theorem HelperMemory.beside (h : HelperMemory H S base mine k g sp fs checker data cap code m)
    (frame : StackFrame S 65536 184 sp) (o : Word) (n : Nat)
    (fit : (o + BitVec.ofNat 64 65536).toNat + n ≤ 65536 + 184)
    (low : (0 - o).toNat + 8 ≤ 2 ^ 64 ∧ n ≤ (0 - o).toNat)
    (high : (120#64 - o).toNat + 64 ≤ 2 ^ 64 ∧ n ≤ (120#64 - o).toNat)
    (object : (48#64 - o).toNat + 32 ≤ 2 ^ 64 ∧ n ≤ (48#64 - o).toNat) :
    Beside sp data cap (sp + o, n) := by
  have at_ (z : Word) : sp + z = sp + o + (z - o) := by
    rw [BitVec.add_assoc, BitVec.add_comm o, BitVec.sub_add_cancel]
  refine ⟨?_, ?_, ?_, fun b mem => ?_⟩
  · have := Apart.behind (a := sp + o) (n := 8) (k := n) (0 - o) low.2 (by omega)
    rw [← at_, show sp + (0 : Word) = sp from BitVec.add_zero sp] at this
    exact this.symm
  · have := Apart.behind (a := sp + o) (n := 64) (k := n) (120#64 - o) high.2 (by omega)
    rw [← at_] at this
    exact this.symm
  · have := Apart.behind (a := sp + o) (n := 32) (k := n) (48#64 - o) object.2 (by omega)
    rw [← at_] at this
    exact this.symm
  · exact ((h.work.away b (List.mem_append_left _ mem)).mono_right (frame.slot o n fit)).symm

/-- A script object on the stack survives calls that miss it and its block. -/
theorem script_keeps {obj : Word} {bytes : List UInt8} (work : HeapWork H S base m mine k)
    (h : HeapScript m obj data cap bytes) (object : Part (obj, 32) S)
    (own : ∀ b ∈ scriptBlocks data cap, b ∈ mine) (keep : H.Keeps rs m heap)
    (gap : ∀ r ∈ rs, Apart r (obj, 32)) (gap2 : ∀ r ∈ rs, ∀ b ∈ scriptBlocks data cap, Apart r b) :
    HeapScript heap obj data cap bytes := by
  have data_ : H.Owned m data bytes.length ∧ Clear rs data bytes.length := by
    rcases h.form with ⟨short, rfl, -, -⟩ | ⟨some, block⟩
    · have part : Part (data, bytes.length) (data, 32) := .head (by omega)
      exact ⟨work.owned (r := (data, bytes.length)) ⟨S, by simp, part.trans object⟩,
        Clear.apart (r := (data, bytes.length)) fun r mem => (gap r mem).mono_right part⟩
    · have part : Part (data, bytes.length) (data, cap) := .head block.fits
      have mem2 : (data, cap) ∈ scriptBlocks data cap := by simp [scriptBlocks_some some]
      exact ⟨work.owned (r := (data, bytes.length)) ⟨(data, cap), by simp [own _ mem2], part⟩,
        Clear.apart (r := (data, bytes.length)) fun r mem =>
          (gap2 r mem _ mem2).mono_right part⟩
  exact h.keeps keep (work.owned (r := (obj, 32)) ⟨S, by simp, object⟩) data_.1
    (Clear.apart (r := (obj, 32)) gap) data_.2

/-- The record survives any step that keeps to such ranges. -/
theorem HelperMemory.after {more : List (Word × Nat)} {j : Nat}
    (h : HelperMemory H S base mine k g sp fs checker data cap code m)
    (frame : StackFrame S 65536 184 sp) (keep : H.Keeps rs m heap)
    (gap : ∀ r ∈ rs, Beside sp data cap r)
    (work : HeapWork H S base heap (scriptBlocks data cap ++ more) j) :
    HelperMemory H S base more j g sp fs checker data cap code heap := by
  have object : Part (sp + 48#64, 32) S := frame.slot 48 32 (by decide)
  obtain ⟨check, saved⟩ := h.keeps frame keep
    (Clear.apart (r := (sp, 8)) fun r mem => (gap r mem).low)
    (Clear.apart (r := (sp + 120#64, 64)) fun r mem => (gap r mem).high)
  exact ⟨work, script_keeps h.work h.script object (fun b mem => List.mem_append_left _ mem) keep
    (fun r mem => (gap r mem).object) fun r mem => (gap r mem).block, check, saved⟩

/-- Stores to other slots of the frame keep the record. -/
theorem HelperMemory.stores {os : List (Word × Nat)}
    (h : HelperMemory H S base mine k g sp fs checker data cap code m)
    (frame : StackFrame S 65536 184 sp) (keep : Changes (spots sp os) m heap)
    (fit : ∀ o ∈ os, (o.1 + BitVec.ofNat 64 65536).toNat + o.2 ≤ 65536 + 184)
    (low : ∀ o ∈ os, (0 - o.1).toNat + 8 ≤ 2 ^ 64 ∧ o.2 ≤ (0 - o.1).toNat)
    (high : ∀ o ∈ os, (120#64 - o.1).toNat + 64 ≤ 2 ^ 64 ∧ o.2 ≤ (120#64 - o.1).toNat)
    (object : ∀ o ∈ os, (48#64 - o.1).toNat + 32 ≤ 2 ^ 64 ∧ o.2 ≤ (48#64 - o.1).toNat) :
    HelperMemory H S base mine k g sp fs checker data cap code heap := by
  refine h.after frame (.changes keep (frame.owned h.work fit)) (fun r mem => ?_)
    (frame.changes h.work keep fit)
  obtain ⟨o, own, rfl⟩ := List.mem_map.mp mem
  exact h.beside frame o.1 o.2 (fit o own) (low o own) (high o own) (object o own)

/-- After the pushed signature has been used, its block is freed. -/
private theorem dropPush {d : Word} {c : Nat} {pat : List UInt8} (ses : Session p H lib S base fs)
    (frame : StackFrame S 65536 184 sp) (room : Room p sp)
    (h : HelperMemory H S base (scriptBlocks d c ++ mine) k g sp fs checker data cap code u.mem)
    (pushed : HeapScript u.mem (sp + 80#64) d c pat)
    (site : CallSite sp fs q (here + 552) u) (mask : q 13 = Eval.Consensus.argument flags)
    (next : ∀ v, CallSite sp fs q (here + 648) v →
      HelperMemory H S base mine k g sp fs checker data cap code v.mem → Served p lib post v) :
    Served p lib post u := by
  have count {v : State} (site : CallSite sp fs q (here + 563) v)
      (h : HelperMemory H S base mine k g sp fs checker data cap code v.mem) :
      Served p lib post v := by
    have linked := ses.code h.work
    obtain ⟨pc, r, f, m0, fs0⟩ := v
    obtain ⟨rfl, top, kept, rfl, df⟩ := site
    dsimp only at *
    obtain ⟨-, t, path, pc, tls, regs, mem⟩ := bodyCount (f := f) (fs := fs0) linked
      ((kept 13 (by simp [calleeSaved])).trans mask)
    exact .code path (next t ⟨pc, by rw [regs]; exact top, by rw [regs]; exact kept, tls,
      path.direction.trans df⟩ (mem ▸ h))
  have linked := ses.code h.work
  have field := pushed.field
  rw [BitVec.add_assoc] at field
  have form := pushed.form
  have short := pushed.short
  obtain ⟨pc, r, f, m0, fs0⟩ := u
  obtain ⟨rfl, top, kept, rfl, df⟩ := site
  dsimp only at *
  obtain ⟨-, t, path, state⟩ := bodyDrop (f := f) (fs := fs0) (data := d) linked room top field
    (fun none => by
      rcases form with ⟨le, -⟩ | ⟨some, -⟩
      · exact le
      · omega) short
    (fun some => by
      rcases form with ⟨-, -, none, -⟩ | ⟨-, block⟩
      · exact absurd none some
      · exact block.ptr)
  have df1 := path.direction.trans df
  by_cases none : c = 0
  · rw [ite_eq_left none] at state
    subst none
    obtain ⟨pc, tls, regs, mem⟩ := state
    exact .code path (count ⟨pc, by rw [regs]; exact top, by rw [regs]; exact kept, tls, df1⟩
      (mem ▸ h))
  rw [ite_eq_right none] at state
  obtain ⟨heap, call, block, keep⟩ := state
  have link := call.changes (os := [(8, 4), (18446744073709551608#64, 8)])
    (StackBlock.spots_cover keep (by decide)) (by decide)
  have h1 := h.stores frame link (by decide) (by decide) (by decide) (by decide)
  have blocks : scriptBlocks d c = [(d, c)] := ite_eq_right none
  have work1 := h1.work.perm (rest := (d, c) :: (scriptBlocks data cap ++ mine))
    (by rw [blocks]; exact List.perm_middle)
  refine .code path (CheckSig.giveBack ses frame (by decide) (by decide) call df1 (by decide)
    work1 (rs := [callRange sp, (d, c)]) .start ⟨callRange sp, by simp, .refl⟩
      ⟨(d, c), by simp, .refl⟩ block fun v site effect work2 _ => ?_)
  have h2 := h1.after frame effect.keeps (fun r mem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · have away := work1.away _ List.mem_cons_self
      have slot (o : Word) (n : Nat) (fit : (o + BitVec.ofNat 64 65536).toNat + n ≤ 65536 + 184) :
          Apart (d, c) (sp + o, n) := away.mono_right (frame.slot o n fit)
      have zero := slot 0 8 (by decide)
      rw [show sp + (0 : Word) = sp from BitVec.add_zero sp] at zero
      exact ⟨zero, slot _ _ (by decide), slot _ _ (by decide), fun b mem =>
        (List.pairwise_cons.mp work1.apart).1 b (List.mem_append_left _ mem)⟩
    · exact h1.beside frame _ _ (by decide) (by decide) (by decide) (by decide)) work2
  have linked2 := ses.code h2.work
  obtain ⟨pc, r2, f2, m2, fs2⟩ := v
  obtain ⟨rfl, top2, kept2, rfl, df2⟩ := site
  dsimp only at *
  obtain ⟨-, w, path2, pc, tls, same, mem⟩ := bodyReload (f := f2) (fs := fs2) linked2 room top2
  refine .code path2 (count ⟨pc, (same 4 (by simp)).trans top2, fun j mem =>
    ((same j (List.mem_cons_of_mem _ mem)).trans (kept2 j mem)).trans (kept j mem), tls,
      path2.direction.trans df2⟩ (mem ▸ h2))

/-- A callee's frame lies below the slots of its caller. -/
theorem apart_under {a b o : Word} {n k : Nat} (at_ : a + BitVec.ofNat 64 k = b)
    (le : k < 2 ^ 63) (fit : o.toNat + n ≤ 2 ^ 63) : Apart (a, k) (b + o, n) := by
  have := Apart.behind (a := a) (n := n) (k := k) (BitVec.ofNat 64 k + o)
    (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  rw [← BitVec.add_assoc, at_] at this
  exact this.symm

/-- The frame of a callee may change. -/
private theorem HelperMemory.below
    (h : HelperMemory H S base mine k g sp fs checker data cap code m)
    (frame : StackFrame S 65536 184 sp) {a : Word} {n : Nat} (at_ : a + BitVec.ofNat 64 n = sp)
    (le : n ≤ 65536) : Beside sp data cap (a, n) := by
  have eq : a = sp + (0#64 - BitVec.ofNat 64 n) := by
    rw [← at_, BitVec.zero_sub, ← BitVec.sub_eq_add_neg, BitVec.add_sub_cancel]
  have fit (o : Word) (j : Nat) (small : o.toNat + j ≤ 2 ^ 63) : Apart (a, n) (sp + o, j) :=
    apart_under at_ (by omega) small
  have zero := fit 0 8 (by decide)
  rw [show sp + (0 : Word) = sp from BitVec.add_zero sp] at zero
  refine ⟨zero, fit _ _ (by decide), fit _ _ (by decide), fun b mem => ?_⟩
  refine ((h.work.away b (List.mem_append_left _ mem)).mono_right (?_ : Part _ _)).symm
  rw [eq]
  refine frame.slot _ _ ?_
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- From the copied script to the script code of the signature version. -/
theorem scriptCode (ses : Session p H lib S base fs) (frame : StackFrame S 65536 184 sp)
    (room : Room p sp) (h : HelperMemory H S base mine (k + 19) g sp fs checker data cap code u.mem)
    (site : CallSite sp fs q (here + 504) u) (mask : q 13 = Eval.Consensus.argument flags)
    (kind : q 3 = if version = .base then 0 else 1) (vec : q 5 = vecSig)
    (operand : Operand p H S base vecSig ptr sig) (small : sig.length ≤ 520)
    (limit : slack code.length ≤ heapLimit)
    (next : ∀ v d c, CallSite sp fs q (here + 648) v →
      HelperMemory H S base mine k g sp fs checker d c (Script.ecdsaScriptCode version code sig)
        v.mem → Served p lib post v) : Served p lib post u := by
  have linked := ses.code h.work
  by_cases legacy : version = .base
  · rw [ite_eq_left legacy] at kind
    simp only [Script.ecdsaScriptCode, legacy, ↓reduceIte] at next
    obtain ⟨pc, r, f, m0, fs0⟩ := u
    obtain ⟨rfl, top, kept, rfl, df⟩ := site
    dsimp only at *
    obtain ⟨-, t, path, heap, call, one, two, keep, field⟩ := bodyPush (f := f) (fs := fs0)
      linked room top ((kept 3 (by simp [calleeSaved])).trans kind)
      ((kept 5 (by simp [calleeSaved])).trans vec)
    have df1 := path.direction.trans df
    have link := call.changes (os := [(80, 32), (18446744073709551608#64, 8)])
      (StackBlock.spots_cover keep (by decide)) (by decide)
    have h1 := h.stores frame link (by decide) (by decide) (by decide) (by decide)
    have empty : HeapScript t.mem (sp + 80#64) (sp + 80#64) 0 [] := by
      refine ⟨.inl ⟨by decide, rfl, rfl, ?_⟩, rfl⟩
      rw [BitVec.add_assoc]
      exact field
    have object : Part (sp + 80#64, 32) S := frame.slot 80 32 (by decide)
    have split (n : Word) : sp - n + n = sp := BitVec.sub_add_cancel sp n
    have inner : StackFrame S 4224 80 (sp - 80#64) :=
      frame.callee (split 80#64).symm (by decide) (by decide) (by decide)
    have low : sp - 80#64 - BitVec.ofNat 64 4224 + BitVec.ofNat 64 4304 = sp := by
      rw [BitVec.sub_sub]; exact split _
    rw [← split 80#64] at call
    refine .code path (pushSignature ses inner call df1 (by decide) h1.work object
      (apart_under low (by decide) (by decide)) empty operand (by omega) one two
      fun v d c site ret ext => ?_)
    rw [split] at site
    have h2 := h1.after (more := scriptBlocks d c ++ mine) frame ext.trail.keeps (fun r mem => by
      simp only [pushRanges, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl
      · exact h1.below frame low (by decide)
      · exact h1.beside frame _ _ (by decide) (by decide) (by decide) (by decide))
      (ext.work.perm (List.perm_append_comm_assoc _ _ _))
    have pushed := ext.script
    have linked2 := ses.code h2.work
    clear ext
    obtain ⟨pc, r2, f2, m2, fs2⟩ := v
    obtain ⟨rfl, top2, kept2, rfl, df2⟩ := site
    dsimp only at *
    obtain ⟨-, w, path2, call2, one2, two2⟩ := bodyDelete (f := f2) (fs := fs2) linked2 room top2
    have df3 := path2.direction.trans df2
    have link2 := call2.changes (os := [(18446744073709551608#64, 8)]) .refl (by decide)
    have h3 := h2.stores frame link2 (by decide) (by decide) (by decide) (by decide)
    have blocks : ∀ b ∈ scriptBlocks d c, b ∈ scriptBlocks data cap ++ (scriptBlocks d c ++ mine) :=
      fun b mem => List.mem_append_right _ (List.mem_append_left _ mem)
    have link3 : Apart (sp + 18446744073709551608#64, 8) (sp + 80#64, 32) :=
      apart_under (by rw [BitVec.add_assoc]; exact BitVec.add_zero sp) (by decide) (by decide)
    have pushed3 : HeapScript w.mem (sp + 80#64) d c (Script.pushEncoding sig) :=
      script_keeps h2.work pushed object blocks (.changes link2 (frame.owned h2.work (by decide)))
        (by simpa [spots] using link3) (fun r mem b own => by
          have := (h2.work.away b (blocks b own)).mono_right (frame.slots (by decide) r mem)
          exact this.symm)
    have inner2 : StackFrame S 4112 192 (sp - 192#64) :=
      frame.callee (split 192#64).symm (by decide) (by decide) (by decide)
    have low2 : sp - 192#64 - BitVec.ofNat 64 4112 + BitVec.ofNat 64 4304 = sp := by
      rw [BitVec.sub_sub]; exact split _
    have object2 : Part (sp + 48#64, 32) S := frame.slot 48 32 (by decide)
    rw [← split 192#64] at call2
    refine .code path2 (deletePattern ses inner2 call2 df3 (by decide) h3.work h3.script object2
      (apart_under low2 (by decide) (by decide)) pushed3 object
      (apart_under low2 (by decide) (by decide)) (fun b mem => List.mem_append_left _ mem) ?_ limit
      one2 (two2.trans ret) fun v d' c' site ext => ?_)
    · unfold Script.pushEncoding
      grind
    rw [split] at site
    have apart := h3.work.apart
    have ranges (r : Word × Nat) (mem : r ∈ deleteRanges (sp - 192#64) (sp + 48#64) data cap)
        (o : Word) (n : Nat) (fit : (o + BitVec.ofNat 64 65536).toNat + n ≤ 65536 + 184)
        (small : o.toNat + n ≤ 2 ^ 63) (clear : Apart (sp + 48#64, 32) (sp + o, n)) :
        Apart r (sp + o, n) := by
      simp only [deleteRanges, List.mem_cons] at mem
      rcases mem with rfl | rfl | mem
      · exact apart_under low2 (by decide) small
      · exact clear
      · exact (h3.work.away r (List.mem_append_left _ mem)).mono_right (frame.slot o n fit)
    have clear (o z : Word) (n j : Nat) (one : n ≤ (z - o).toNat)
        (two : (z - o).toNat + j ≤ 2 ^ 64) : Apart (sp + o, n) (sp + z, j) := by
      have := Apart.behind (a := sp + o) (n := j) (k := n) (z - o) one two
      rw [BitVec.add_assoc, BitVec.add_comm o, BitVec.sub_add_cancel] at this
      exact this.symm
    have zero : sp + (0 : Word) = sp := BitVec.add_zero sp
    have low3 : ∀ r ∈ deleteRanges (sp - 192#64) (sp + 48#64) data cap, Apart r (sp, 8) := by
      intro r mem
      have := ranges r mem 0 8 (by decide) (by decide) (clear _ _ _ _ (by decide) (by decide))
      rwa [zero] at this
    obtain ⟨check, saved⟩ := h3.keeps frame ext.trail.keeps (Clear.apart (r := (sp, 8)) low3)
      (Clear.apart (r := (sp + 120#64, 64)) fun r mem => ranges r mem _ _ (by decide) (by decide)
        (clear _ _ _ _ (by decide) (by decide)))
    have pushed4 := script_keeps h3.work pushed3 object blocks ext.trail.keeps
      (fun r mem => ranges r mem _ _ (by decide) (by decide)
        (clear _ _ _ _ (by decide) (by decide))) (fun r mem b own => by
        simp only [deleteRanges, List.mem_cons] at mem
        rcases mem with rfl | rfl | mem
        · exact ((h3.work.away b (blocks b own)).mono_right inner2.inside).symm
        · exact ((h3.work.away b (blocks b own)).mono_right object2).symm
        · exact (List.pairwise_append.mp apart).2.2 r mem b (List.mem_append_left _ own))
    have h4 : HelperMemory H S base (scriptBlocks d c ++ mine) k g sp fs2 checker d' c'
        (Script.findAndDelete code (Script.pushEncoding sig)) v.mem :=
      ⟨ext.work, ext.script, check, saved⟩
    exact dropPush ses frame room h4 pushed4
      ⟨site.pc, site.top, fun j mem => ((site.kept j mem).trans (kept2 j mem)).trans (kept j mem),
        site.tls, site.direction⟩ mask fun v => next v d' c'
  · rw [ite_eq_right legacy] at kind
    simp only [Script.ecdsaScriptCode, legacy, ↓reduceIte] at next
    obtain ⟨pc, r, f, m0, fs0⟩ := u
    obtain ⟨rfl, top, kept, rfl, df⟩ := site
    dsimp only at *
    obtain ⟨-, t, path, pc, tls, regs, mem⟩ := bodyVersion (f := f) (fs := fs0) linked
      ((kept 3 (by simp [calleeSaved])).trans kind)
    exact .code path (next t data cap ⟨pc, by rw [regs]; exact top, by rw [regs]; exact kept, tls,
      path.direction.trans df⟩ (mem ▸ ⟨h.work.fewer, h.script, h.checker, h.saved⟩))

end BtcLean.Impl.ISA.X86.CheckSig
