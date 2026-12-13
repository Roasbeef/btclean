import BtcLean.Impl.ISA.X86.SigOpLoop
import BtcLean.Impl.ISA.Core.CounterContext

/-!
  # The x86-64 signature counter

  The initial cursor depends on the storage mode. The saved guard
  and register spills lie above the writable part of the
  counter frame. This lets the reader run on arbitrary script suffixes
  while keeping the return path intact.

  Checked claims:
  * The linked counter returns the low word of sigOpCount from the
    pinned entry, under the stated input and frame conditions.
  * The result is the natural count under the worst-case size bound.
  * The counter restores the caller. At return every read outside
    the two frames retains its entry value.
-/

namespace BtcLean.Impl.ISA.X86.SigOps

open BtcLean.Impl.ISA.Scan (Framed read_eight)
open BtcLean.Script BtcLean.Impl.ISA.Core.Count
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE store64 DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word extend_small word_sub)

set_option maxRecDepth 8192

variable {bytes : List UInt8} {p stop base sp fs : Word} {m out : Memory}
  {r : Nat → Word} {accurate : Bool}

/-- The nested call uses 96 more bytes below the counter's 72-byte frame. -/
abbrev Input (base sp fs : Word) (r : Nat → Word) (m : Memory)
    (p stop : Word) (bytes : List UInt8) : Prop :=
  Context sp 96 72 m base coreAMD64SigOps (target base) coreAMD64GetOp
    (r 7) p stop (fs + 40) bytes

/-- The x86-64 result, preserved registers, stack return and frame at the caller. -/
def Returned (r : Nat → Word) (fs : Word) (m : Memory) (value : Word) (t : State) : Prop :=
  t.pc = readLE m (r 4) 8 ∧ t.fsBase = fs ∧ GetOp.Restored r t.regs ∧ t.regs 0 = value ∧
    Framed m t.mem (r 4 - 168) 168

private def pushes (sp : Word) (r : Nat → Word) (m : Memory) : Memory :=
  [(64#64, r 14), (56#64, r 13), (48#64, r 12), (40#64, r 5), (32#64, r 3)].foldl
    (fun heap field => store64 heap (sp + field.1) field.2) m

private def save (sp fs p : Word) (r : Nat → Word) (m : Memory) : Memory :=
  store64 (store64 (pushes sp r m) (sp + 24) (readLE m (fs + 40) 8)) (sp + 16) p

private theorem pushed (sp : Word) (r : Nat → Word) (m : Memory) :
    Framed m (pushes sp r m) sp 72 := by
  simp only [pushes, List.foldl_cons, List.foldl_nil, store64]
  iterate 5
    apply Framed.write
    · decide
  exact fun _ _ _ => rfl

private theorem framed (sp fs p : Word) (r : Nat → Word) (m : Memory) :
    Framed m (save sp fs p r m) sp 72 :=
  Framed.write (by decide) (Framed.write (by decide) (pushed sp r m))

private theorem zeroAdd (x : Word) : 0 + x = x := BitVec.zero_add x

private theorem restore (t : Nat → Word) (f : Flags)
    (ctx : Input base sp fs r m p stop bytes) (stack : sp = r 4 - 72)
    (done : Complete base sp fs r accurate (save sp fs p r m) (sigOpCount accurate bytes)
      ⟨base + 163, t, f, out, fs⟩) :
    Finishes ⟨base + 163, t, f, out, fs⟩
      (Returned r fs m (zx (word (sigOpCount accurate bytes)))) := by
  obtain ⟨_, keep, writes, _, count⟩ := done
  dsimp only at keep writes count
  have frame := framed sp fs p r m
  have same := combined (by decide) frame writes
  have hm := same.mapped ctx.text ctx.counter
  have top : t 4 = sp := keep.1
  have canary : readLE out (sp + 24) 8 = readLE out (fs + 40) 8 := by
    rw [same _ _ ctx.canary, savedWord writes (by decide) (by decide)]
    simp (disch := decide) only [save, store64, DisjointRead.read_field, read_eight]
  x86_block hm
  simp only [zeroAdd, top, canary]
  simp only [beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ite_false]
  x86_block hm
  have up : sp + 72 = r 4 := by rw [stack, BitVec.sub_add_cancel]
  have low : sp - word 96 = r 4 - 168 := by
    rw [stack]
    unfold word
    bv_decide
  rw [low] at same
  rw [top]
  simp only [BitVec.reduceAdd, show (32 : Word) = 32#64 by rfl]
  simp (disch := decide) only [savedWord writes, save, pushes, List.foldl_cons, List.foldl_nil,
    store64, DisjointRead.read_field, read_eight]
  refine ⟨?_, rfl, ⟨?_, rfl, rfl, rfl, rfl, rfl, keep.2.2.2.2⟩, ?_, same⟩
  · exact congrArg (fun a => readLE m a 8) up
  · change sp + (72 + 8) = _
    simpa only [BitVec.add_assoc] using congrArg (· + (8 : Word)) up
  · change zx (t 3) = _
    rw [count, again]

private theorem start (t : Nat → Word) (f : Flags)
    (ctx : Input base sp fs r m p stop bytes) (stack : sp = r 4 - 72)
    (top : t 4 = sp) (obj : t 14 = r 7) (saved : t 15 = r 15)
    (flag : (t 13).truncate 8 = if accurate then 1 else 0)
    (size : t 6 = zx (readLE m (r 7 + 28) 4)) (pos : t 2 = p) :
    Finishes ⟨base + 57, t, f, save sp fs p r m, fs⟩
      (Returned r fs m (zx (word (sigOpCount accurate bytes)))) := by
  have frame := framed sp fs p r m
  obtain ⟨site, view, data⟩ := ctx.ready (by decide) frame
  have cursor : readLE (save sp fs p r m) (sp + 16) 8 = p := read_eight ..
  have load : t 6 = zx (readLE (save sp fs p r m) (r 7 + 28) 4) := by
    erw [frame _ _ ((upper ctx.header).field 28 4 (by decide))]
    exact size
  have hm := site.counter
  have launch : ∀ u flags, Held sp r accurate u →
      u 6 = zx (readLE (save sp fs p r m) (r 7 + 28) 4) → u 2 = p →
      u 5 = word invalidOpcode.toNat → u 3 = zx (word 0) →
      Finishes ⟨base + 144, u, flags, save sp fs p r m, fs⟩
        (Returned r fs m (zx (word (sigOpCount accurate bytes)))) := by
    intro u flags held tag atStart old count
    obtain ⟨s, prefixPath, test⟩ := first (fs := fs) flags hm held site.last tag atStart old count
    obtain ⟨⟨pc, regs, fl, heap, seg⟩, path, done⟩ := loop bytes s site view data cursor test
    have pcEq : pc = base + 163 := done.1
    have eq : seg = fs := done.2.2.2.1
    subst pc seg
    rw [Nat.zero_add] at done
    obtain ⟨before, after, rest, ret⟩ := restore regs fl ctx stack done
    exact ⟨before, after, prefixPath.trans (path.trans rest), ret⟩
  x86_block hm
  simp only [zeroAdd, top]
  refine launch _ _ ?_ ?_ ?_ ?_ ?_
  · exact ⟨top, rfl, flag, obj, saved⟩
  · exact load
  · exact pos
  · rfl
  · rfl

private theorem leTest (x y : Word) :
    (decide (x.toNat < y.toNat) || x == y) = decide (x.toNat ≤ y.toNat) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
  rw [← BitVec.toNat_inj]
  omega

private def spills (sp fs : Word) (r : Nat → Word) (m : Memory) : Memory :=
  store64 (pushes sp r m) (sp + 24) (readLE m (fs + 40) 8)

private theorem choose (t : Nat → Word) (f : Flags)
    (ctx : Input base sp fs r m p stop bytes) (stack : sp = r 4 - 72)
    (top : t 4 = sp) (obj : t 14 = r 7) (saved : t 15 = r 15)
    (flag : (t 13).truncate 8 = if accurate then 1 else 0)
    (size : t 6 = zx (readLE m (r 7 + 28) 4))
    (direct : t 2 = r 7) (ref : t 7 = r 7) :
    Finishes ⟨base + 42, t, f, spills sp fs r m, fs⟩
      (Returned r fs m (zx (word (sigOpCount accurate bytes)))) := by
  have frame : Framed m (spills sp fs r m) sp 72 :=
    Framed.write (by decide) (pushed sp r m)
  have hm := frame.mapped (upper ctx.text) ctx.counter
  have ptr : readLE (spills sp fs r m) (r 7) 8 = readLE m (r 7) 8 := by
    have sep := (upper ctx.header).field 0 8 (by decide)
    simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using frame _ _ sep
  x86_block hm
  rw [leTest, size, show ((28 : Word).truncate 32).zeroExtend 64 = 28 by decide]
  have bound := ctx.view.bound
  rcases ctx.storage with ⟨tag, small, inline⟩ | ⟨tag, data⟩
  · have le : (word bytes.length).toNat ≤ (28 : Word).toNat := by
      rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      exact small
    rw [tag, zeroWord (by omega), GetOp.low (by omega), ite_eq_left (decide_eq_true le)]
    x86_block hm
    simp only [zeroAdd, top, direct.trans inline]
    refine start _ _ ctx stack ?_ ?_ ?_ ?_ ?_ ?_
    · exact top
    · exact obj
    · exact saved
    · exact flag
    · exact size
    · exact direct.trans inline
  · have large := (externalZ bound).1
    rw [tag, zeroWord (by omega), GetOp.low (by omega),
      ite_eq_right (fun h => (Nat.not_le.mpr large) (of_decide_eq_true h))]
    x86_block hm
    simp only [zeroAdd, show ∀ x : Word, x + 0 = x from BitVec.add_zero, top, ref, ptr, data]
    refine start _ _ ctx stack ?_ ?_ ?_ ?_ ?_ ?_
    · exact top
    · exact obj
    · exact saved
    · exact flag
    · exact size
    · rfl

private theorem resume {pc : Word} {t : Nat → Word} {post : State → Prop} {flags : Flags}
    (valid : Mapped base coreAMD64SigOps m)
    (run : Mapped base coreAMD64SigOps m → Finishes ⟨pc, t, flags, m, fs⟩ post) :
    Finishes ⟨pc, t, flags, m, fs⟩ post := run valid

private theorem pushOffset (s a b : Word) : s + a - b = s + (a - b) := by
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]

local macro "saveBlock " safe:ident : tactic =>
  `(tactic|
    (apply resume
     · apply mapped_store $safe
       · decide
       · assumption
     intro current
     x86_block current 42))

private theorem lowByte (x : Word) : (zx x).truncate 8 = x.truncate 8 := by
  unfold zx
  bv_decide

private theorem execute (f : Flags) (ctx : Input base sp fs r m p stop bytes)
    (stack : sp = r 4 - 72) (flag : (r 6).truncate 8 = if accurate then 1 else 0) :
    Finishes ⟨base, r, f, m, fs⟩ (Returned r fs m (zx (word (sigOpCount accurate bytes)))) := by
  have hm := ctx.counter
  have text := upper ctx.text
  have top : r 4 = sp + 72 := by rw [stack, BitVec.sub_add_cancel]
  conv => lhs; arg 1; rw [← BitVec.add_zero base]
  x86_block hm
  rw [top]
  iterate 5
    simp only [pushOffset, BitVec.reduceSub]
    saveBlock text
  have copy := pushed sp r m _ _ (upper ctx.canary)
  have field : readLE (pushes sp r m) (r 7 + 28) 4 = readLE m (r 7 + 28) 4 :=
    pushed sp r m _ _ ((upper ctx.header).field 28 4 (by decide))
  simp only [pushes, List.foldl_cons, List.foldl_nil, store64] at copy field
  simp only [zeroAdd, show sp + 32#64 - 32 = sp from BitVec.add_sub_cancel _ _, copy, field]
  refine choose _ _ ctx stack ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> first | rfl | exact (lowByte _).trans flag

/-- The relocated x86-64 counter retires RET with the low word of the
Lean count zero-extended in RAX. -/
theorem returns_word (bias : Word) (r : Nat → Word) (m : Memory) (fs : Word) (f : Flags)
    (p stop : Word) (bytes : List UInt8) (accurate : Bool)
    (ctx : Input (bias + coreAMD64SigOpsBase) (r 4 - 72) fs r m p stop bytes)
    (flag : (r 6).truncate 8 = if accurate then 1 else 0) :
    Finishes ⟨bias + coreAMD64SigOpsBase, r, f, m, fs⟩
      (Returned r fs m (zx (word (sigOpCount accurate bytes)))) :=
  execute f ctx rfl flag

/-- Whenever the maximum possible count fits in a signed 32-bit word,
the pinned counter returns the exact Lean count with the caller restored. -/
theorem returns_getSigOpCount (bias : Word) (r : Nat → Word) (m : Memory) (fs : Word)
    (f : Flags) (p stop : Word) (bytes : List UInt8) (accurate : Bool)
    (ctx : Input (bias + coreAMD64SigOpsBase) (r 4 - 72) fs r m p stop bytes)
    (flag : (r 6).truncate 8 = if accurate then 1 else 0)
    (fits : 20 * bytes.length < 2 ^ 31) :
    Finishes ⟨bias + coreAMD64SigOpsBase, r, f, m, fs⟩
      (Returned r fs m (word (sigOpCount accurate bytes))) := by
  have run := returns_word bias r m fs f p stop bytes accurate ctx flag
  rw [(exactCount accurate bytes fits).2] at run
  exact run

end BtcLean.Impl.ISA.X86.SigOps
